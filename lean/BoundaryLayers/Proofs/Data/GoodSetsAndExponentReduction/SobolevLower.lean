/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Data.Surface
import BoundaryLayers.Proofs.Found.SurfaceGraphArea.Main
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Lowering the Sobolev exponent in the estimate of SZ17 L279–283. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoundaryLayers

private theorem finite_surface {d : ℕ} (Ω : Domain d) (hd : 2 ≤ d) :
    IsFiniteMeasure (surface Ω) := by
  have hclass : InDomainClass Ω Ω.interior Ω.normal :=
    Or.inl ⟨1, le_rfl, 0, by simp [dilatedDomain], by simp [EqOn]⟩
  obtain ⟨R, hR, hsub⟩ :=
    (Ω.bounded.closure.subset frontier_subset_closure).subset_ball_lt 0 (0 : Point d)
  obtain ⟨C, _, hupper⟩ := DomainSurfaceBall.proof Ω hd
  have hcover : (univ : Set (Point d)) ≤ᵐ[surface Ω] Metric.ball 0 R :=
    (ae_restrict_mem isClosed_frontier.measurableSet :
      ∀ᵐ x ∂surface Ω, x ∈ boundary Ω).mono fun _ hx _ => hsub hx
  exact ⟨(measure_mono_ae hcover).trans_lt
    ((hupper Ω.interior Ω.normal hclass 0 R hR).trans_lt ENNReal.ofReal_lt_top)⟩

private theorem normLp_lower {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → E} {p q : ℝ}
    (hq : 1 ≤ q) (hqp : q ≤ p) (hf : MemLp f (exponent p) μ) :
    normLp q μ f ≤ (μ univ ^ (1 / q - 1 / p)).toReal * normLp p μ f := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hp₀ : 0 < p := hq₀.trans_le hqp
  have hpow : 0 ≤ 1 / q - 1 / p :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hq₀ hqp)
  have hfinite : μ univ ^ (1 / q - 1 / p) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hpow (measure_ne_top μ univ)
  have hexp : exponent q ≤ exponent p := ENNReal.ofReal_le_ofReal hqp
  have hnorm := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    hexp hf.aestronglyMeasurable
  have hpt : (exponent p).toReal = p := ENNReal.toReal_ofReal hp₀.le
  have hqt : (exponent q).toReal = q := ENNReal.toReal_ofReal hq₀.le
  rw [hpt, hqt] at hnorm
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hfinite) hnorm
  simpa only [normLp, ← toReal_eLpNorm, ENNReal.toReal_mul, mul_comm] using hreal

/-- Apply the finite-measure estimate to the value and the same weak gradient. -/
public theorem DataSobolevLower.proof : DataSobolevLower.Stmt := by
  intro d Ω hd p q hq hqp
  let : IsFiniteMeasure (surface Ω) := finite_surface Ω hd
  let K := (surface Ω univ ^ (1 / q - 1 / p)).toReal
  let C := max 1 K
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro ι _ u B hu
  obtain ⟨hu, G, hG, hGp, hbound⟩ := hu
  have hexp : exponent q ≤ exponent p := ENNReal.ofReal_le_ofReal hqp
  refine ⟨hu.mono_exponent hexp, G, hG, hGp.mono_exponent hexp, ?_⟩
  have hu₀ : 0 ≤ normLp p (surface Ω) u := lpNorm_nonneg
  have hG₀ : 0 ≤ normLp p (surface Ω) G := lpNorm_nonneg
  calc
    _ ≤ K * normLp p (surface Ω) u + K * normLp p (surface Ω) G :=
      add_le_add (normLp_lower hq hqp hu) (normLp_lower hq hqp hGp)
    _ ≤ C * normLp p (surface Ω) u + C * normLp p (surface Ω) G :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hu₀)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hG₀)
    _ = C * (normLp p (surface Ω) u + normLp p (surface Ω) G) := (mul_add ..).symm
    _ ≤ C * B := mul_le_mul_of_nonneg_left hbound (zero_le_one.trans (le_max_left _ _))

end BoundaryLayers
