/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Class
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Orthogonal inward chart coordinates for the divergence formula, SLN L13641–13665. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace BoundaryLayers

private theorem frame_orthogonal {k d : ℕ} {ν : Point d}
    {E : Point k →ₗᵢ[ℝ] Point d}
    (hE : LinearMap.range E.toLinearMap = {x | inner ℝ x ν = 0}) (z : Point k) :
    inner ℝ (E z) ν = 0 := by
  have hz : E z ∈ LinearMap.range E.toLinearMap := ⟨z, rfl⟩
  change E z ∈ (LinearMap.range E.toLinearMap : Set (Point d)) at hz
  rwa [hE] at hz

private theorem frame_decompose {k d : ℕ} {ν : Point d} {E : Point k →ₗᵢ[ℝ] Point d}
    (hν : ‖ν‖ = 1) (hE : LinearMap.range E.toLinearMap = {x | inner ℝ x ν = 0})
    (x : Point d) : ∃ (z : Point k) (t : ℝ), E z - t • ν = x := by
  let a := inner ℝ x ν
  have hm : x - a • ν ∈ LinearMap.range E.toLinearMap := by
    change x - a • ν ∈ (LinearMap.range E.toLinearMap : Set (Point d))
    rw [hE]
    change inner ℝ (x - a • ν) ν = 0
    simp [a, inner_sub_left, real_inner_smul_left, hν]
  obtain ⟨z, hz⟩ := hm
  change E z = x - a • ν at hz
  exact ⟨z, -a, by rw [hz]; simp⟩

private def inwardLinear {k d : ℕ} (ν : Point d) (E : Point k →ₗᵢ[ℝ] Point d) :
    WithLp 2 (Point k × ℝ) →ₗ[ℝ] Point d :=
  (E.toLinearMap.comp (LinearMap.fst ℝ (Point k) ℝ) -
    (LinearMap.snd ℝ (Point k) ℝ).smulRight ν).comp
    (WithLp.linearEquiv 2 ℝ (Point k × ℝ)).toLinearMap

/-- The inward frame uses the tangent isometry and the unit vector pointing into the domain. -/
def inwardFrame {k d : ℕ} (ν : Point d) (E : Point k →ₗᵢ[ℝ] Point d)
    (hν : ‖ν‖ = 1) (hE : LinearMap.range E.toLinearMap = {x | inner ℝ x ν = 0}) :
    WithLp 2 (Point k × ℝ) ≃ₗᵢ[ℝ] Point d := by
  let L : WithLp 2 (Point k × ℝ) →ₗᵢ[ℝ] Point d :=
    { toLinearMap := inwardLinear ν E
      norm_map' := by
        intro y
        have ho := frame_orthogonal hE y.ofLp.1
        have hs : inner ℝ (E y.ofLp.1) (y.ofLp.2 • ν) = 0 := by
          rw [real_inner_smul_right, ho, mul_zero]
        apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
        change ‖E y.ofLp.1 - y.ofLp.2 • ν‖ ^ 2 = ‖y‖ ^ 2
        rw [norm_sub_sq_real, hs, E.norm_map, norm_smul, hν, mul_one,
          WithLp.prod_norm_sq_eq_of_L2]
        change _ = ‖y.ofLp.1‖ ^ 2 + ‖y.ofLp.2‖ ^ 2
        ring }
  refine LinearIsometryEquiv.ofSurjective L fun x => ?_
  obtain ⟨z, t, h⟩ := frame_decompose hν hE x
  exact ⟨WithLp.toLp 2 (z, t), h⟩

/-- The physical chart is a translation of the orthogonal inward frame. -/
public def inwardChart {k d : ℕ} (p ν : Point d) (E : Point k →ₗᵢ[ℝ] Point d)
    (hν : ‖ν‖ = 1) (hE : LinearMap.range E.toLinearMap = {x | inner ℝ x ν = 0}) :
    (Point k × ℝ) ≃ₜ Point d :=
  ((WithLp.homeomorphProd 2 (Point k) ℝ).symm.trans
    (inwardFrame ν E hν hE).toHomeomorph).trans (Homeomorph.addLeft p)

public theorem inwardChart_apply {k d : ℕ} (p ν : Point d) (E : Point k →ₗᵢ[ℝ] Point d)
    (hν : ‖ν‖ = 1) (hE : LinearMap.range E.toLinearMap = {x | inner ℝ x ν = 0})
    (z : Point k) (t : ℝ) :
    inwardChart p ν E hν hE (z, t) = p + E z - t • ν := by
  change p + (E z - t • ν) = p + E z - t • ν
  exact (add_sub_assoc _ _ _).symm

public theorem inwardChart_measure {k d : ℕ} (p ν : Point d) (E : Point k →ₗᵢ[ℝ] Point d)
    (hν : ‖ν‖ = 1) (hE : LinearMap.range E.toLinearMap = {x | inner ℝ x ν = 0}) :
    MeasurePreserving (inwardChart p ν E hν hE) volume volume :=
  (measurePreserving_add_left volume p).comp
    ((inwardFrame ν E hν hE).measurePreserving.comp (WithLp.volume_preserving_toLp _ _))

/-- The graph is precisely the frontier inside the open chart cylinder. -/
public theorem graph_frontier {d : ℕ} {D : Set (Point d)} {p ν : Point d} {ρ : ℝ}
    {E : Point (d - 1) →ₗᵢ[ℝ] Point d} {h : Point (d - 1) → ℝ}
    (hD : IsOpen D) (hρ : 0 < ρ) (hg : BoundaryGraph D p ν ρ E h)
    {z : Point (d - 1)} {t : ℝ} (hz : z ∈ Metric.ball 0 ρ) (ht : t ∈ Ioo (-ρ) ρ) :
    p + E z - t • ν ∈ frontier D ↔ t = h z := by
  let e := inwardChart p ν E hg.1 hg.2.1
  let B := Metric.ball (0 : Point (d - 1)) ρ ×ˢ Ioo (-ρ) ρ
  have hB : IsOpen B := Metric.isOpen_ball.prod isOpen_Ioo
  have hb := hg.2.2.2.2.2.2
  have hh := abs_lt.mp (hg.2.2.2.2.2.1 z hz)
  have hγ : h z ∈ Ioo (-ρ) ρ := ⟨by linarith [hh.1], by linarith [hh.2]⟩
  rw [← inwardChart_apply p ν E hg.1 hg.2.1]
  change (z, t) ∈ e ⁻¹' frontier D ↔ _
  rw [e.preimage_frontier, frontier, (e.continuous.isOpen_preimage D hD).interior_eq]
  constructor
  · rintro ⟨hcl, hn⟩
    have hle : h z ≤ t := by
      have hs : closure (e ⁻¹' D ∩ B) ⊆ {x : Point (d - 1) × ℝ | h x.1 ≤ x.2} :=
        closure_minimal
          (fun x hx => ((hb x.1 hx.2.1 x.2 hx.2.2).1 (by
            have H : e x ∈ D := hx.1
            rwa [show e x = p + E x.1 - x.2 • ν from inwardChart_apply _ _ _ _ _ _ _] at H)).le)
          (isClosed_le (hg.2.2.1.continuous.comp continuous_fst) continuous_snd)
      exact hs (hB.closure_inter ⟨hcl, hz, ht⟩)
    have ht' : t ≤ h z := le_of_not_gt fun hl => hn (by
      simpa only [mem_preimage, e, inwardChart_apply] using (hb z hz t ht).2 hl)
    exact le_antisymm ht' hle
  · rintro rfl
    refine ⟨?_, ?_⟩
    · have hc : h z ∈ closure (Ioo (h z) ρ) := by
        rw [closure_Ioo hγ.2.ne]
        exact ⟨le_rfl, hγ.2.le⟩
      have him := mem_closure_image ((continuous_const.prodMk continuous_id :
        Continuous (fun s : ℝ => (z, s))).continuousAt) hc
      refine closure_mono ?_ him
      rintro _ ⟨s, hs, rfl⟩
      simpa only [mem_preimage, e, inwardChart_apply] using
        (hb z hz s ⟨hγ.1.trans hs.1, hs.2⟩).2 hs.1
    · intro hs
      exact lt_irrefl _ ((hb z hz _ hγ).1 (by
        simpa only [mem_preimage, e, inwardChart_apply] using hs))

/-- The supporting unit normal and the graph density give the unnormalized graph conormal. -/
public theorem graph_normal {d : ℕ} {D : Set (Point d)} {n : Point d → Point d}
    {p ν : Point d} {ρ : ℝ} {E : Point (d - 1) →ₗᵢ[ℝ] Point d}
    {h : Point (d - 1) → ℝ} (hD : IsOpen D) (hρ : 0 < ρ)
    (hg : BoundaryGraph D p ν ρ E h)
    (hs : ∀ q ∈ frontier D, ‖n q‖ = 1 ∧ D ⊆ halfSpace (n q) (inner ℝ q (n q)))
    {z : Point (d - 1)} (hz : z ∈ Metric.ball 0 ρ) (w : Point (d - 1)) (v : ℝ) :
    let q := p + E z - h z • ν
    Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2) * inner ℝ (E w - v • ν) (n q) =
      fderiv ℝ h z w - v := by
  intro q
  let γ := fun z => p + E z - h z • ν
  have hγ (y : Point (d - 1)) (hy : y ∈ Metric.ball 0 ρ) :
      γ y ∈ frontier D := by
    have hh := abs_lt.mp (hg.2.2.2.2.2.1 y hy)
    exact (graph_frontier hD hρ hg hy ⟨by linarith [hh.1], by linarith [hh.2]⟩).2 rfl
  obtain ⟨hn, hsup⟩ := hs q (hγ z hz)
  have hcl : closure D ⊆ {x | inner ℝ x (n q) ≤ inner ℝ q (n q)} :=
    closure_minimal (fun x hx => show inner ℝ x (n q) ≤ inner ℝ q (n q) from
      (show inner ℝ x (n q) < inner ℝ q (n q) from hsup hx).le)
      (isClosed_le (continuous_id.inner continuous_const) continuous_const)
  let a := inner ℝ ν (n q)
  have ha : 0 < a := by
    have hh := abs_lt.mp (hg.2.2.2.2.2.1 z hz)
    have ht : (h z + ρ) / 2 ∈ Ioo (-ρ) ρ := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have hlt : h z < (h z + ρ) / 2 := by linarith [hh.2]
    have hi := hsup ((hg.2.2.2.2.2.2 z hz _ ht).2 hlt)
    change inner ℝ (p + E z - ((h z + ρ) / 2) • ν) (n q) < inner ℝ q (n q) at hi
    simp only [q, inner_sub_left, real_inner_smul_left] at hi
    by_contra! ha
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlt.le) ha]
  have htang (u : Point (d - 1)) : inner ℝ (E u) (n q) = a * fderiv ℝ h z u := by
    let F := fun y => inner ℝ (γ y) (n q)
    have hm : IsLocalMax F z :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hz)
        fun y hy => hcl ((hγ y hy).1)
    let L := E.toContinuousLinearMap - (fderiv ℝ h z).smulRight ν
    have hγd : HasFDerivAt γ L z :=
      (E.toContinuousLinearMap.hasFDerivAt.const_add p).sub
        (((hg.2.2.1.differentiable (by simp) z).hasFDerivAt).smul_const ν)
    have hf := (hγd.inner ℝ (hasFDerivAt_const (n q) z)).fderiv
    have hh := congrArg (fun l : Point (d - 1) →L[ℝ] ℝ => l u)
      (hm.fderiv_eq_zero.symm.trans hf)
    simp only [zero_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, inner_zero_right, zero_add,
      L, sub_apply, LinearIsometry.coe_toContinuousLinearMap,
      ContinuousLinearMap.smulRight_apply, inner_sub_left, real_inner_smul_left] at hh
    dsimp [a]
    nlinarith
  obtain ⟨s, t, hst⟩ := frame_decompose hg.1 hg.2.1 (n q)
  have ht : t = -a := by
    have ht' := congrArg (fun x => inner ℝ x ν) hst
    simp only [inner_sub_left, frame_orthogonal hg.2.1, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hg.1, one_pow, mul_one, zero_sub] at ht'
    simpa [a, real_inner_comm] using congrArg Neg.neg ht'
  let r := (InnerProductSpace.toDual ℝ (Point (d - 1))).symm (fderiv ℝ h z)
  have hs' : s = a • r := by
    apply (InnerProductSpace.toDual ℝ (Point (d - 1))).injective
    ext u
    have h := htang u
    rw [← hst, inner_sub_right, real_inner_smul_right,
      frame_orthogonal hg.2.1, mul_zero, sub_zero, E.inner_map_map] at h
    rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
    rw [real_inner_comm] at h
    exact h
  have hnorm := (inwardFrame ν E hg.1 hg.2.1).norm_map (WithLp.toLp 2 (s, t))
  change ‖E s - t • ν‖ = ‖WithLp.toLp 2 (s, t)‖ at hnorm
  rw [hst, hn] at hnorm
  have hr : ‖r‖ = ‖fderiv ℝ h z‖ := (InnerProductSpace.toDual ℝ _).symm.norm_map _
  have hsq := congrArg (fun x : ℝ => x ^ 2) hnorm
  simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, hs', ht,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ha, hr] at hsq
  have hdens : a * Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2) = 1 := by
    apply (sq_eq_sq₀ (by positivity) zero_le_one).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  rw [inner_sub_left, real_inner_smul_left, htang]
  change Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2) * (a * fderiv ℝ h z w - v * a) = _
  rw [show a * fderiv ℝ h z w - v * a = a * (fderiv ℝ h z w - v) by ring,
    ← mul_assoc, mul_comm _ a, hdens, one_mul]

end BoundaryLayers
