/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.PointsNorm.Geometry
import BoundaryLayers.Proofs.Regularity.PointsNorm.Differentiability
import BoundaryLayers.Proofs.Regularity.Charts.Main
import BoundaryLayers.Proofs.Regularity.Series.CapInverse
import BoundaryLayers.Proofs.Regularity.LocalForm.Cap
import BoundaryLayers.Proofs.Regularity.LocalForm.Geometry

/-! The first polar coefficient and differentiation on the boundary. -/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers.PointsNorm

variable {D : ℕ} {ι : Type} [Fintype ι]

public theorem boundary_criterion (hD : 1 ≤ D) {Ω : Domain (D + 1)}
    {U : Set (Point D)} {ψ : Point D → Point (D + 1)} (hψ : BoundaryChart Ω U ψ)
    {a : Point D} (ha : a ∈ U) {v b : Point (D + 1) → Vec ι}
    {e : Point D →ₗᵢ[ℝ] Point (D + 1)}
    (he : ∀ z, inner ℝ (Ω.normal (ψ a)) (e z) = 0) {δ M : ℝ} (hδ : 0 < δ)
    (h : ∀ w, ‖w‖ = 1 → inner ℝ (Ω.normal (ψ a)) w = 0 →
      ∀ r, 0 < r → r < δ → ∀ x ∈ boundary Ω,
      Ω.normal x = nearPoint (Ω.normal (ψ a)) w r →
      ‖v x - v (ψ a) - r • b w‖ ≤ M * r ^ 2) :
    DifferentiableWithinAt ℝ v (boundary Ω) (ψ a) ↔
      ∃ L : Point (D + 1) →L[ℝ] Vec ι, ∀ w, ‖w‖ = 1 →
        inner ℝ (Ω.normal (ψ a)) w = 0 → b w = L w := by
  let ν := Ω.normal (ψ a)
  let n := Ω.normal ∘ ψ
  let Q := e.toContinuousLinearMap.adjoint
  obtain ⟨hns, _, hunit, _⟩ := LocalForm.chartNormal_facts hψ
  have hν : ‖ν‖ = 1 := hunit a ha
  obtain ⟨V, X, hV, hX, hXU, hXn, hXi⟩ :=
    chart_radial_inverse hψ hψ.isOpen (Subset.rfl : U ⊆ U)
  have hνV : ν ∈ V := by simpa [ν] using (hXi a ha 1 one_pos).1
  have hXa : X ν = a := by simpa [ν] using (hXi a ha 1 one_pos).2
  let cap := capPoint ν e
  have hcap0 : cap 0 = ν := by simp [cap, capPoint]
  have hcaps : ContDiffAt ℝ ∞ cap 0 := by
    apply (Series.contDiffOn_capPoint ν e).contDiffAt
    exact Metric.ball_mem_nhds _ one_pos
  let z := X ∘ cap
  have hz : ContDiffAt ℝ ∞ z 0 := by
    have ht := (hX ν hνV).contDiffAt (hV.mem_nhds hνV)
    rw [← hcap0] at ht
    exact ht.comp 0 hcaps
  have hz0 : z 0 = a := by
    change X (cap 0) = a
    rw [hcap0, hXa]
  let f := (v ∘ ψ) ∘ z
  let p := Q ∘ n
  have hp : ContDiffAt ℝ ∞ p a :=
    Q.contDiff.contDiffAt.comp a ((hns a ha).contDiffAt (hψ.isOpen.mem_nhds ha))
  have hp0 : p a = 0 := by
    change e.toContinuousLinearMap.adjoint ν = 0
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
    exact he y
  have hev : (v ∘ ψ) =ᶠ[𝓝 a] f ∘ p := by
    have hpos : ∀ᶠ y in 𝓝 a, 0 < inner ℝ ν (n y) := by
      apply ((continuousAt_const (y := ν)).inner ((hns a ha).contDiffAt
          (hψ.isOpen.mem_nhds ha)).continuousAt).eventually
      exact Ioi_mem_nhds (by change 0 < inner ℝ ν ν; rw [real_inner_self_eq_norm_sq, hν]; norm_num)
    filter_upwards [hψ.isOpen.mem_nhds ha, hpos] with y hy hy'
    have hc : cap (p y) = n y := Series.capPoint_adjoint hν he (hunit y hy) hy'
    have hyX : X (n y) = y := by simpa [n] using (hXi y hy 1 one_pos).2
    change v (ψ y) = v (ψ (X (cap (p y))))
    rw [hc, hyX]
  have hdiff : DifferentiableAt ℝ (v ∘ ψ) a ↔ DifferentiableAt ℝ f 0 := by
    constructor
    · intro hv
      rw [← hz0] at hv
      exact hv.comp 0 (hz.differentiableAt (by simp))
    · intro hf
      rw [← hp0] at hf
      exact (hf.comp a (hp.differentiableAt (by simp))).congr_of_eventuallyEq hev
  have hnear : ∀ᶠ t : Point D in 𝓝 0, cap t ∈ V :=
    hcaps.continuousAt (by rw [hcap0]; exact hV.mem_nhds hνV)
  obtain ⟨ε,hε,hεV⟩ := Metric.mem_nhds_iff.mp hnear
  let η := min δ (min ε 1)
  have hη : 0 < η := lt_min hδ (lt_min hε one_pos)
  have hpolar (w : Point D) (hw : ‖w‖ = 1) (r : ℝ) (hr : 0 < r) (hrη : r < η) :
      ‖f (r • w) - f 0 - r • b (e w)‖ ≤ M * r ^ 2 := by
    have hcap : cap (r • w) = nearPoint ν (e w) r := by
      change capPoint ν e (r • w) = nearPoint ν (e w) r
      rw [capPoint, nearPoint, norm_smul, Real.norm_of_nonneg hr.le, hw, mul_one, map_smul]
    have hnorm : ‖r • w‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hw, mul_one]
    have hrε := hrη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hr1 := hrη.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hrδ := hrη.trans_le (min_le_left _ _)
    have hhV : cap (r • w) ∈ V := hεV (by simpa [Metric.mem_ball, dist_zero_right, hnorm] using hrε)
    have hhU : z (r • w) ∈ U := hXU hhV
    have hnor : ‖cap (r • w)‖ = 1 := Series.norm_capPoint hν he (by simpa [hnorm] using hr1.le)
    have hh := h (e w) (by rwa [e.norm_map]) (he w) r hr hrδ _ (hψ.mapsTo _ hhU)
      ((hXn _ hhV hnor).trans hcap)
    change ‖v (ψ (z (r • w))) - v (ψ (z 0)) - r • b (e w)‖ ≤ _
    rwa [hz0]
  rw [← ((RegCharts.proof D Ω hD).2.1 (Vec ι) U ψ v hψ a ha), hdiff,
    differentiable_iff_polar hη hpolar]
  constructor
  · rintro ⟨L,hL⟩
    refine ⟨L.comp Q, fun w hw hwo => ?_⟩
    have hc := Series.cap_coordinates hν he w
    rw [hwo, zero_smul, zero_add] at hc
    change e (Q w) = w at hc
    have hn' : ‖Q w‖ = 1 := by rw [← e.norm_map, hc, hw]
    simpa only [hc, ContinuousLinearMap.comp_apply] using hL (Q w) hn'
  · rintro ⟨L,hL⟩
    exact ⟨L.comp e.toContinuousLinearMap, fun w hw => hL (e w) (by rwa [e.norm_map]) (he w)⟩

end BoundaryLayers.PointsNorm
