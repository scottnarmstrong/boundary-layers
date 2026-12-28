/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowColumns.Decay
import all BoundaryLayers.Proofs.Regularity.Graphs.Energy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Integral of a rotated decaying flow. -/

open ContinuousLinearMap Filter MeasureTheory NormedSpace Set
open scoped Topology

noncomputable section

namespace BoundaryLayers.TailAnalytic

variable {U F : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [CompleteSpace U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

local notation "End" => U →L[ℂ] U

@[expose] public def shiftedGenerator (B : End) (a : ℝ) : End :=
  (Complex.I * (a : ℂ)) • ContinuousLinearMap.id ℂ U + B

omit [FiniteDimensional ℂ U] in
private theorem shifted_flow (B : End) (a t : ℝ) (u : U) :
    exp ((t : ℂ) • shiftedGenerator B a) u =
      Complex.exp ((t : ℂ) * (Complex.I * (a : ℂ))) • exp ((t : ℂ) • B) u := by
  let z : ℂ := (t : ℂ) * (Complex.I * (a : ℂ))
  have hs : (t : ℂ) • shiftedGenerator B a = algebraMap ℂ End z + (t : ℂ) • B := by
    rw [shiftedGenerator, smul_add, smul_smul, Algebra.algebraMap_eq_smul_one]
    rfl
  have hball (A : End) : A ∈ Metric.eball (0 : End) (expSeries ℂ End).radius := by
    rw [expSeries_radius_eq_top]
    exact edist_lt_top _ _
  rw [hs, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (Algebra.commutes z _) (hball _) (hball _),
    ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ]
  rfl

omit [FiniteDimensional ℂ U] in
private theorem norm_shifted_flow (B : End) (a t : ℝ) (u : U) :
    ‖exp ((t : ℂ) • shiftedGenerator B a) u‖ = ‖exp ((t : ℂ) • B) u‖ := by
  rw [shifted_flow, norm_smul, Complex.norm_exp]
  have hz : ((t : ℂ) * (Complex.I * (a : ℂ))).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hz, Real.exp_zero, one_mul]

public theorem shifted_isUnit (B : End) (a : ℝ) {C : ℝ} (hC : 0 < C)
    (hB : ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • B)‖ ≤ C * Real.exp (-(t / C))) :
    IsUnit (shiftedGenerator B a) := by
  let D := shiftedGenerator B a
  have hD : Decays D := by
    simpa [D, shiftedGenerator] using SlowColumns.decays_shift_rescale B zero_lt_one hC a hB
  have hi : Function.Injective D := by
    apply (injective_iff_map_eq_zero D.toLinearMap).2
    intro u hu
    change D u = 0 at hu
    have hconst (t : ℝ) : Graphs.flow D t u = u := by
      have h := Graphs.flowIntertwine (0 : ℂ →L[ℂ] ℂ) D
        ((ContinuousLinearMap.id ℂ ℂ).smulRight u) ?_ t 1
      · simpa [Graphs.flow] using h.symm
      · intro x
        simp [hu]
    have hlim : Tendsto (fun t : ℝ => Graphs.flow D t u) atTop (𝓝 0) := by
      simpa only [Graphs.flow] using hD u
    exact tendsto_nhds_unique (by simpa only [hconst] using hlim :
      Tendsto (fun _ : ℝ => u) atTop (𝓝 0)) tendsto_const_nhds |>.symm
  let e := (LinearEquiv.ofInjectiveEndo D.toLinearMap hi).toContinuousLinearEquiv
  exact ⟨⟨D, e.symm.toContinuousLinearMap, by ext u; exact e.apply_symm_apply u,
    by ext u; exact e.symm_apply_apply u⟩, rfl⟩

public theorem integral_rotated_flow (B : End) (a : ℝ) {C : ℝ} (hC : 0 < C)
    (hB : ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • B)‖ ≤ C * Real.exp (-(t / C)))
    (P : U →L[ℂ] F) (u : U) :
    (∫ t in Ioi (0 : ℝ), Complex.exp ((t : ℂ) * (Complex.I * (a : ℂ))) •
      P (exp ((t : ℂ) • B) u)) = - P (Ring.inverse (shiftedGenerator B a) u) := by
  let D := shiftedGenerator B a
  obtain ⟨b, hb⟩ := shifted_isUnit B a hC hB
  change (b : End) = D at hb
  let v := Ring.inverse D u
  have hv : D v = u := by
    change (D * Ring.inverse D) u = u
    rw [← hb, Ring.inverse_unit, Units.mul_inv]
    rfl
  let g : ℝ → F := fun t => P (Graphs.flow D t v)
  let f : ℝ → F := fun t => P (Graphs.flow D t u)
  have hderiv (t : ℝ) : HasDerivAt g (f t) t := by
    have h := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (Graphs.derivFlow D t v)
    change HasDerivAt g (P (D (Graphs.flow D t v))) t at h
    have he : D (Graphs.flow D t v) = Graphs.flow D t u := by
      rw [Graphs.flow, Graphs.flow, ← mul_apply_eq_comp,
        Graphs.commute_flow (Commute.refl D) t, mul_apply_eq_comp, hv]
    rwa [he] at h
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hD : Decays D := by
      simpa [D, shiftedGenerator] using SlowColumns.decays_shift_rescale B zero_lt_one hC a hB
    simpa only [g, Graphs.flow, map_zero, Function.comp_def] using
      (P.continuous.tendsto (0 : U)).comp (hD v)
  have hint : IntegrableOn f (Ioi 0) := by
    let A := ‖P‖ * C * ‖u‖
    have hmajor : IntegrableOn (fun t : ℝ => A * Real.exp (-(t / C))) (Ioi 0) := by
      have heq (t : ℝ) : -(t / C) = -C⁻¹ * t := by rw [div_eq_mul_inv]; ring
      simpa only [IntegrableOn, heq] using
        (integrableOn_exp_mul_Ioi (neg_neg_of_pos (inv_pos.mpr hC)) 0).const_mul A
    refine Integrable.mono' hmajor ?_ ?_
    · exact ((P.restrictScalars ℝ).continuous.comp (continuous_iff_continuousAt.mpr
        fun t => (Graphs.derivFlow D t u).continuousAt)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      calc
        ‖f t‖ ≤ ‖P‖ * ‖Graphs.flow D t u‖ := P.le_opNorm _
        _ = ‖P‖ * ‖exp ((t : ℂ) • B) u‖ := by rw [Graphs.flow, norm_shifted_flow]
        _ ≤ ‖P‖ * ((C * Real.exp (-(t / C))) * ‖u‖) := by
          gcongr
          exact ((exp ((t : ℂ) • B)).le_opNorm u).trans
            (mul_le_mul_of_nonneg_right (hB t ht.le) (norm_nonneg u))
        _ = A * Real.exp (-(t / C)) := by dsimp [A]; ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ => hderiv t) hint hlim
  simp only [f, g, Graphs.flow_zero, zero_sub, v] at h
  simpa only [D, Graphs.flow, shifted_flow, map_smul] using h

end BoundaryLayers.TailAnalytic
