/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Domain
public import BoundaryLayers.Proofs.Expansion.DomainGeometry.Exterior
public import BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.PoincareHardy
import all BoundaryLayers.Proofs.Found.ConvexPoincareAndHardy.PoincareHardy
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Poincaré's inequality in balls around boundary points of a smooth domain without convexity.
Expansion paper, (4.4). -/

open MeasureTheory Set Filter Metric
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.DomainGeometry

variable {d m : ℕ}

/-- The first exit of the segment from `x` in `D` to `y` outside of `D`. -/
private theorem firstExit {D : Set (Point d)} (ho : IsOpen D) {x y : Point d} (hx : x ∈ D)
    (hy : y ∉ D) :
    ∃ b ∈ Ioc (0 : ℝ) 1, along x y b ∈ frontier D ∧ MapsTo (along x y) (Ico 0 b) D := by
  let T := Icc (0 : ℝ) 1 ∩ along x y ⁻¹' Dᶜ
  have hTc : IsCompact T :=
    isCompact_Icc.inter_right (ho.isClosed_compl.preimage (along_continuous x y))
  have hT1 : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, by simpa [along] using hy⟩
  obtain ⟨b, hb, hmin⟩ := hTc.exists_isLeast ⟨1, hT1⟩
  have hb0 : 0 < b := by
    refine hb.1.1.lt_of_ne fun h => hb.2 ?_
    rw [← h]
    simpa [along] using hx
  have hmaps : MapsTo (along x y) (Ico 0 b) D := fun t ht => by
    by_contra h
    exact ht.2.not_ge (hmin ⟨⟨ht.1, ht.2.le.trans hb.1.2⟩, h⟩)
  refine ⟨b, ⟨hb0, hb.1.2⟩, ?_, hmaps⟩
  rw [ho.frontier_eq]
  refine ⟨?_, hb.2⟩
  have hbc : b ∈ closure (Ico (0 : ℝ) b) := by
    rw [closure_Ico hb0.ne]
    exact ⟨hb0.le, le_rfl⟩
  exact (along_continuous x y).continuousAt.continuousWithinAt.mem_closure hbc hmaps

end BoundaryLayers.DomainGeometry

namespace BoundaryLayers

open DomainGeometry

/-- Poincaré's inequality in balls around boundary points. Expansion paper, (4.4). -/
public theorem Expansion.DomainPoincare.proof : Expansion.DomainPoincare.Stmt := by
  intro d Ω hd
  obtain ⟨θ, hθ, hθ4, hext⟩ := SmoothDomain.exists_exterior_ball Ω hd
  set K : ℝ := (θ ^ d)⁻¹ with hK
  have hK0 : 0 < K := by positivity
  have hK1 : 1 ≤ K := one_le_inv_iff₀.2 ⟨by positivity, pow_le_one₀ hθ.le (by linarith)⟩
  set C := 2 * Real.sqrt (K * (2 : ℝ) ^ d) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, ?_⟩
  intro m p hp s hs v hv hz
  have ho : IsOpen Ω.interior := Collar.isOpen_domain Ω
  let A := Ω.interior ∩ Metric.ball p s
  let B := Metric.ball p s \ Ω.interior
  have hoA : IsOpen A := ho.inter Metric.isOpen_ball
  have hmB : MeasurableSet B := Metric.isOpen_ball.measurableSet.diff ho.measurableSet
  have hbdA : Bornology.IsBounded A := Metric.isBounded_ball.subset inter_subset_right
  have hbdB : Bornology.IsBounded B := Metric.isBounded_ball.subset sdiff_subset
  obtain ⟨c, hc⟩ := hext p hp s hs
  have hcB : Metric.ball c (θ * s) ⊆ B := fun y hy =>
    ⟨(hc hy).1, fun h => (hc hy).2 (subset_closure h)⟩
  have hvolAB : volume A ≤ ENNReal.ofReal K * volume B := by
    have h1 : volume (Metric.ball c (θ * s)) =
        ENNReal.ofReal (θ ^ d) * volume (Metric.ball (0 : Point d) s) := by
      rw [Measure.addHaar_ball_mul_of_pos volume c hθ, finrank_euclideanSpace, Fintype.card_fin]
    calc volume A ≤ volume (Metric.ball p s) := measure_mono inter_subset_right
      _ = volume (Metric.ball (0 : Point d) s) := Measure.addHaar_ball_center _ _ _
      _ = ENNReal.ofReal K * volume (Metric.ball c (θ * s)) := by
        rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul hK0.le, hK,
          inv_mul_cancel₀ (pow_pos hθ d).ne', ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by gcongr
  have hfinite : volume B ≠ ⊤ := hbdB.measure_lt_top.ne
  have hpos : volume B ≠ 0 :=
    ((Metric.measure_ball_pos volume c (mul_pos hθ hs)).trans_le (measure_mono hcB)).ne'
  have hm := memLp_two_of_continuousOn hbdA hv.continuousOn_local
  have hmg := memLp_two_of_continuousOn hbdA hv.continuousOn_grad_local
  refine lpBound_of_energy hm.aestronglyMeasurable ?_ ?_
  · exact mul_nonneg (mul_nonneg hC0.le hs.le) lpNorm_nonneg
  let f := A.indicator (fun z => ENNReal.ofReal (‖gradVec v z‖ ^ 2))
  have hf : Measurable f :=
    measurable_indicator_of_continuousOn hoA.measurableSet
      (ENNReal.continuous_ofReal.comp_continuousOn
        ((hv.continuousOn_grad_local.mono subset_closure).norm.pow 2))
  have hseg := integratedSegment hoA.measurableSet hmB hf
    (fun x _ => ENNReal.ofReal (‖v x‖ ^ 2)) (2 * s) (fun x hx y hy => by
      obtain ⟨b, hb, hbfr, hinside⟩ := firstExit ho hx.1 hy.2
      have hball : MapsTo (along x y) (Icc 0 1) (Metric.ball p s) :=
        fun _ ht => along_mem_convex (convex_ball p s) hx.2 hy.1 ht
      have hco : MapsTo (along x y) (Ico 0 b) A :=
        fun _ ht => ⟨hinside ht, hball ⟨ht.1, ht.2.le.trans hb.2⟩⟩
      have hcc : MapsTo (along x y) (Icc 0 b) (closure A) := by
        rw [← closure_Ico hb.1.ne]
        exact (closure_mono hco).trans ((along_continuous x y).closure_preimage_subset A)
      have hdist : dist x y ≤ 2 * s := by
        have hx' := Metric.mem_ball.mp hx.2
        have hy' := Metric.mem_ball.mp hy.1
        rw [dist_comm y p] at hy'
        linarith [dist_triangle x p y]
      have hz' : v (along x y b) = 0 := hz ⟨hbfr, hball ⟨hb.1.le, hb.2⟩⟩
      simpa only [hz', zero_sub, norm_neg] using segmentFTC v A hv x y hb.1 hb.2 hdist
        hcc (fun _ ht => hco ⟨ht.1.le, ht.2⟩))
  have hmax : max (volume A) (volume B) ≤ ENNReal.ofReal K * volume B :=
    max_le hvolAB (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 hK1))
  rw [show (∫⁻ z, f z) = energy (volume.restrict A) (gradVec v) from
    lintegral_indicator hoA.measurableSet _, energy_eq hmg] at hseg
  have hseg' := hseg.trans (mul_le_mul_left hmax _)
  apply measure_cancel hpos hfinite
  rw [energy, ← lintegral_mul_const' _ _ hfinite]
  refine (le_of_eq (lintegral_congr fun _ => by
    rw [lintegral_const, Measure.restrict_apply_univ])).trans (hseg'.trans (le_of_eq ?_))
  have hconst : ENNReal.ofReal ((C * s * normLp 2 (volume.restrict A) (gradVec v)) ^ 2) =
      ENNReal.ofReal K * (ENNReal.ofReal ((2 * s) ^ 2) * (ENNReal.ofReal (2 ^ d) *
        ENNReal.ofReal (normLp 2 (volume.restrict A) (gradVec v) ^ 2))) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ d),
      ← ENNReal.ofReal_mul (sq_nonneg (2 * s)), ← ENNReal.ofReal_mul hK0.le]
    congr 1
    rw [hC]
    simp only [mul_pow, Real.sq_sqrt (show 0 ≤ K * (2 : ℝ) ^ d by positivity)]
    ring
  rw [hconst]
  ring

end BoundaryLayers
