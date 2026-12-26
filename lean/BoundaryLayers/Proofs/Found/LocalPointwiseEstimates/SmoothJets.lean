/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.DataBounds
public import BoundaryLayers.Statements.Found.FlatRegularity
import BoundaryLayers.Proofs.Found.LocalPointwiseEstimates.WeakBridge
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The smooth loads have weak jets on the normalized cap.
PROOF §1.3 and SZ16 L985–1011. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal

noncomputable section

namespace BoundaryLayers.LocalPointwise

variable {d m : ℕ}

/-- Read the successive classical coordinate derivatives in weak-jet order. -/
public def coordinateJet (u : Field d m) : List (Fin d) → Field d m
  | [] => u
  | i :: w => derivCoord i (coordinateJet u w)

private theorem coordinateJet_control {S : Set (Point d)} {u : Field d m} {k : ℕ} {B : ℝ}
    (hu : JetControl k 1 S B u) {w : List (Fin d)} (hw : w.length ≤ k) :
    JetControl (k - w.length) 1 S B (coordinateJet u w) := by
  induction w with
  | nil => simpa [coordinateJet] using hu
  | cons i w ih =>
    have hw' : w.length ≤ k := by simp at hw; omega
    have he : k - w.length = k - (i :: w).length + 1 := by simp at hw ⊢; omega
    have hh := ih hw'
    rw [he] at hh
    simpa [coordinateJet] using hh.deriv (by norm_num : (0 : ℝ) < 1) i

/-- A zero-order bound on a set of finite measure gives Lebesgue-space membership. -/
public theorem memLp_of_control {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (Point d)} [IsFiniteMeasure (volume.restrict S)] (hS : MeasurableSet S)
    {u : Point d → F} {k : ℕ} {a B : ℝ} (hu : JetControl k a S B u) :
    MemLp u 2 (volume.restrict S) := by
  obtain ⟨U, _, hSU, huU⟩ := hu.1
  refine MemLp.of_bound ((huU.continuousOn.mono hSU).aestronglyMeasurable hS) B
    ((ae_restrict_mem hS).mono fun x hx => ?_)
  simpa using hu.2 0 (Nat.zero_le _) x hx

/-- The fixed normalized ball supplies a common bound for the norms of data jets. -/
public def ballNormFactor (d : ℕ) : ℝ :=
  1 + normLp 2 (volume.restrict (Metric.ball (0 : Point d) 2)) (fun _ => (1 : ℝ))

public theorem ballNormFactor_pos (d : ℕ) : 0 < ballNormFactor d :=
  add_pos_of_pos_of_nonneg zero_lt_one lpNorm_nonneg

/-- A bounded load restricted to a normalized cap has its fixed volume bound. -/
public theorem normLp_of_control {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (Point d)} (hS : MeasurableSet S) (hSB : S ⊆ Metric.ball 0 2)
    {u : Point d → F} {k : ℕ} {a B : ℝ} (hB : 0 ≤ B) (hu : JetControl k a S B u) :
    normLp 2 (volume.restrict S) u ≤ ballNormFactor d * B := by
  let μ := volume.restrict S
  let μB := volume.restrict (Metric.ball (0 : Point d) 2)
  have hμ : μ ≤ μB := Measure.restrict_mono hSB le_rfl
  let : IsFiniteMeasure μB := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top⟩
  let : IsFiniteMeasure μ := isFiniteMeasure_of_le μB hμ
  have hL := memLp_of_control hS hu
  have hnorm : ∀ᵐ x ∂μ, ‖u x‖ ≤ (fun _ => B) x :=
    (ae_restrict_mem hS).mono fun x hx => by simpa using hu.2 0 (Nat.zero_le _) x hx
  have hμB : MemLp (fun (_ : Point d) => B) 2 μB := memLp_const _
  have he := ENNReal.toReal_mono hμB.eLpNorm_ne_top
    ((eLpNorm_mono_ae_real hL.aestronglyMeasurable hnorm).trans
      (eLpNorm_mono_measure (fun _ => B) hμ))
  rw [toReal_eLpNorm, toReal_eLpNorm] at he
  have hconst := lpNorm_const_smul (p := (2 : ℝ≥0∞)) B (fun (_ : Point d) => (1 : ℝ)) μB
  have hbnn : (‖B‖₊ : ℝ) = B := Real.norm_of_nonneg hB
  simp only [Pi.smul_def, smul_eq_mul, mul_one, hbnn] at hconst
  simp only [normLp, exponent, ENNReal.ofReal_ofNat, ballNormFactor]
  rw [hconst] at he
  exact he.trans (by change _ ≤ (1 + lpNorm _ 2 μB) * B; nlinarith)

public theorem weakJet_of_control {S : Set (Point d)} (hS : IsOpen S)
    (hSB : S ⊆ Metric.ball 0 2) {u : Field d m} {k : ℕ} {B : ℝ}
    (hu : JetControl k 1 S B u) :
    HasWeakJet k S u (coordinateJet u) := by
  let μ := volume.restrict S
  let μB := volume.restrict (Metric.ball (0 : Point d) 2)
  let : IsFiniteMeasure μB := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top⟩
  let : IsFiniteMeasure μ := isFiniteMeasure_of_le μB (Measure.restrict_mono hSB le_rfl)
  refine ⟨EventuallyEq.rfl, fun w hw => memLp_of_control hS.measurableSet
    (coordinateJet_control hu hw), fun w hw => ?_⟩
  have hj := coordinateJet_control hu hw.le
  have hj' := hj.mono (show 0 + 1 ≤ k - w.length by omega) zero_le_one le_rfl Subset.rfl le_rfl
  have hgrad : JetControl 0 1 S ((Fintype.card (Fin d × Fin m) : ℝ) * B)
      (gradVec (coordinateJet u w)) := by
    apply JetControl.vec zero_le_one
    intro i
    simpa using ((hj'.deriv (by norm_num : (0 : ℝ) < 1) i.1).coord zero_le_one i.2)
  obtain ⟨U, _, hSU, huU⟩ := hj.1
  exact classicalWeakGradient hS (huU.mono hSU) (memLp_of_control hS.measurableSet hj)
    (memLp_of_control hS.measurableSet hgrad)

public theorem coordinateJet_norm {S : Set (Point d)} (hS : IsOpen S)
    (hSB : S ⊆ Metric.ball 0 2) {u : Field d m} {k : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hu : JetControl k 1 S B u) {w : List (Fin d)} (hw : w.length ≤ k) :
    normLp 2 (volume.restrict S) (coordinateJet u w) ≤ ballNormFactor d * B :=
  normLp_of_control hS.measurableSet hSB hB (coordinateJet_control hu hw)

end BoundaryLayers.LocalPointwise
