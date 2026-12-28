/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LocalForm.Geometry
public import BoundaryLayers.Proofs.Regularity.LocalForm.Divided
public import BoundaryLayers.Proofs.Regularity.LocalForm.Cap

/-! Uniform polar geometry of the centered terms in the local form. -/

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace BoundaryLayers.LocalForm

variable {D : ℕ}

@[expose] public def centerVector (n : Point D → Point (D + 1))
    (p : (Point D × Point D) × ℝ) : Point (D + 1) :=
  project (n p.1.1) (dividedDiff n (p.1.1, p.2 • p.1.2) p.1.2)

private theorem deriv_tangent {U : Set (Point D)} {n : Point D → Point (D + 1)}
    (hU : IsOpen U) (hn : ContDiffOn ℝ ∞ n U) (hu : ∀ a ∈ U, ‖n a‖ = 1)
    {a : Point D} (ha : a ∈ U) (v : Point D) :
    ⟪n a, fderiv ℝ n a v⟫ = 0 := by
  have hUa := hU.mem_nhds ha
  have h := ((hn.contDiffAt hUa).differentiableAt (by simp)).hasFDerivAt.norm_sq
  have he : (fun a => ‖n a‖ ^ 2) =ᶠ[𝓝 a] fun _ => (1 : ℝ) := by
    filter_upwards [hUa] with x hx
    simp [hu x hx]
  have hz := DFunLike.congr_fun ((h.congr_of_eventuallyEq he.symm).unique
    (hasFDerivAt_const (1 : ℝ) a)) v
  simpa [innerSL_apply_apply] using hz

/-- The projected divided difference is smooth and nonzero on a common strip for the centers. -/
public theorem exists_center_strip {U T : Set (Point D)} {n : Point D → Point (D + 1)}
    (hU : IsOpen U) (hn : ContDiffOn ℝ ∞ n U) (hu : ∀ a ∈ U, ‖n a‖ = 1)
    (hi : ∀ a ∈ U, Function.Injective (fderiv ℝ n a))
    (hT : IsCompact T) (hTU : T ⊆ U) :
    ∃ (W : Set ((Point D × Point D) × ℝ)) (r : ℝ), IsOpen W ∧ 0 < r ∧ r ≤ 1 ∧
      (T ×ˢ {s | (1 : ℝ) / 2 ≤ ‖s‖ ∧ ‖s‖ ≤ 2}) ×ˢ Icc (-r) r ⊆ W ∧
      ContDiffOn ℝ ∞ (centerVector n) W ∧
      ∀ p ∈ W, (p.1.1, p.2 • p.1.2) ∈ segmentDomain U ∧
        0 < ⟪n p.1.1, n (p.1.1 + p.2 • p.1.2)⟫ ∧ centerVector n p ≠ 0 := by
  let q : (Point D × Point D) × ℝ → Point D × Point D := fun p => (p.1.1, p.2 • p.1.2)
  let V := q ⁻¹' segmentDomain U
  have hV : IsOpen V := (isOpen_segmentDomain hU).preimage (by dsimp [q]; fun_prop)
  have ha : MapsTo (fun p : (Point D × Point D) × ℝ => p.1.1) V U := by
    intro p hp
    have hh := hp (0 : ℝ) ⟨le_rfl, zero_le_one⟩
    simpa [q] using hh
  have hb : MapsTo (fun p : (Point D × Point D) × ℝ => p.1.1 + p.2 • p.1.2) V U := by
    intro p hp
    have hh := hp (1 : ℝ) ⟨zero_le_one, le_rfl⟩
    simpa [q] using hh
  have hna := hn.comp (by fun_prop) ha
  have hnb := hn.comp (by fun_prop) hb
  have hZ : ContDiffOn ℝ ∞ (centerVector n) V := by
    have hd := (contDiffOn_dividedDiff hU hn).comp
      (show ContDiffOn ℝ ∞ q V by dsimp [q]; fun_prop) (mapsTo_preimage _ _)
    have hv := hd.clm_apply (show ContDiffOn ℝ ∞ (fun p : (Point D × Point D) × ℝ => p.1.2) V by fun_prop)
    exact hv.sub ((hna.inner ℝ hv).smul hna)
  let O := {p | 0 < ⟪n p.1.1, n (p.1.1 + p.2 • p.1.2)⟫ ∧ centerVector n p ≠ 0}
  let W := V ∩ O
  have hW : IsOpen W := by
    have hI : IsOpen (V ∩ (fun p : (Point D × Point D) × ℝ =>
        ⟪n p.1.1, n (p.1.1 + p.2 • p.1.2)⟫) ⁻¹' Ioi 0) :=
      (hna.continuousOn.inner hnb.continuousOn).isOpen_inter_preimage hV isOpen_Ioi
    have hZ' : IsOpen (V ∩ centerVector n ⁻¹' {0}ᶜ) :=
      hZ.continuousOn.isOpen_inter_preimage hV isClosed_singleton.isOpen_compl
    have he : W =
        (V ∩ (fun p : (Point D × Point D) × ℝ =>
          ⟪n p.1.1, n (p.1.1 + p.2 • p.1.2)⟫) ⁻¹' Ioi 0) ∩
          (V ∩ centerVector n ⁻¹' {0}ᶜ) := by
      ext p
      change (p ∈ V ∧ 0 < ⟪n p.1.1, n (p.1.1 + p.2 • p.1.2)⟫ ∧ centerVector n p ≠ 0) ↔
        (p ∈ V ∧ 0 < ⟪n p.1.1, n (p.1.1 + p.2 • p.1.2)⟫) ∧
        (p ∈ V ∧ centerVector n p ≠ 0)
      tauto
    rw [he]
    exact hI.inter hZ'
  let S := {s : Point D | (1 : ℝ) / 2 ≤ ‖s‖ ∧ ‖s‖ ≤ 2}
  have hS : IsCompact S := by
    have he : S = Metric.closedBall 0 2 ∩ {s | (1 : ℝ) / 2 ≤ ‖s‖} := by
      ext s
      simp [S, Metric.mem_closedBall, dist_zero_right, and_comm]
    rw [he]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have h0 : (T ×ˢ S) ×ˢ ({0} : Set ℝ) ⊆ W := by
    rintro ⟨⟨a, s⟩, r⟩ ⟨⟨ha, hs⟩, hr⟩
    have hr' : r = 0 := hr
    subst r
    have haU := hTU ha
    have hs0 : s ≠ 0 := by
      intro he
      have hh := hs.1
      rw [he, norm_zero] at hh
      norm_num at hh
    refine ⟨?_, ?_, ?_⟩
    · intro t _
      simpa [q] using haU
    · simp [hu a haU]
    · have hz := deriv_tangent hU hn hu haU s
      simpa [centerVector, dividedDiff_zero, project, hz] using
        (show fderiv ℝ n a s ≠ 0 from fun he => hs0 (hi a haU (by simpa using he)))
  obtain ⟨r, hr, hrW⟩ := compact_radius_strip (hT.prod hS) hW h0
  let r' := min r 1
  refine ⟨W, r', hW, lt_min hr zero_lt_one, min_le_right _ _,
    (Set.prod_mono (Subset.refl _) (Icc_subset_Icc (by dsimp [r']; linarith [min_le_left r 1])
      (min_le_left _ _))).trans hrW, hZ.mono inter_subset_left, ?_⟩
  exact fun _ hp => ⟨hp.1, hp.2⟩

/-- A positive cap pulls back to a radial cone whenever the center vector is nonzero. -/
public theorem capCone_center_formula {U : Set (Point D)} {n : Point D → Point (D + 1)}
    (hU : IsOpen U) (hn : ContDiffOn ℝ ∞ n U)
    {a s : Point D} {r : ℝ} (hr : 0 < r) (hν : ‖n a‖ = 1)
    {e : Point D →ₗᵢ[ℝ] Point (D + 1)} (he : ∀ u, ⟪n a, e u⟫ = 0)
    (hseg : (a, r • s) ∈ segmentDomain U) (hpos : 0 < ⟪n a, n (a + r • s)⟫)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (B : ℝ × Point D → V) :
    let Z := centerVector n ((a, s), r)
    capCone (n a) e B (n (a + r • s)) =
      r • (‖Z‖ • B (r * ‖Z‖, ‖Z‖⁻¹ • e.toContinuousLinearMap.adjoint Z)) := by
  let Z := centerVector n ((a, s), r)
  let L := e.toContinuousLinearMap.adjoint
  have hLν : L (n a) = 0 := by
    apply ext_inner_right ℝ
    intro w
    rw [show ⟪L (n a), w⟫ = ⟪n a, e w⟫ by exact ContinuousLinearMap.adjoint_inner_left _ _ _,
      he, inner_zero_left]
  have hp (w : Point (D + 1)) : L (project (n a) w) = L w := by
    simp [project, map_sub, map_smul, hLν]
  have hpν : ∀ w : Point (D + 1), ⟪n a, project (n a) w⟫ = 0 := by
    intro w
    simp [project, inner_sub_right, real_inner_smul_right, hν]
  have hnorm : ‖L Z‖ = ‖Z‖ := by
    rw [adjoint_norm_project hν he]
    have hzorth : ⟪n a, Z⟫ = 0 := hpν _
    simp [project, hzorth]
  have hdiv := dividedDiff_apply hU hn hseg
  change dividedDiff n (a, r • s) (r • s) = _ at hdiv
  rw [map_smul] at hdiv
  have hL : L (n (a + r • s)) = r • L Z := by
    have h := congrArg L hdiv
    rw [map_smul, map_sub, hLν, sub_zero] at h
    simpa [Z, centerVector, hp] using h.symm
  rw [capCone, ite_eq_left hpos]
  change cone 0 B (L (n (a + r • s))) = _
  rw [hL, cone, sub_zero, norm_smul, Real.norm_of_nonneg hr.le, hnorm]
  change (r * ‖Z‖) • B (r * ‖Z‖, (r * ‖Z‖)⁻¹ • r • L Z) =
    r • ‖Z‖ • B (r * ‖Z‖, ‖Z‖⁻¹ • L Z)
  have hc : (r * ‖Z‖)⁻¹ * r = ‖Z‖⁻¹ := by
    rw [mul_inv, mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  rw [smul_smul, hc, mul_smul]

end BoundaryLayers.LocalForm
