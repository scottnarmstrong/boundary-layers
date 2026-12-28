/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Pole
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.ExpDecay

/-! Integrating the phase-adjusted equations. -/

open MeasureTheory Set Filter
open scoped Topology

namespace BoundaryLayers.BallSlope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [NormedSpace ℂ E] [CompleteSpace E] in
public theorem decay_limit {f : ℝ → E} {C b : ℝ} (hb : 0 < b)
    (h : ∀ t ≥ 0, ‖f t‖ ≤ C * Real.exp (-(t * b))) : Tendsto f atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hz := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hb))
  have hlim : Tendsto (fun t : ℝ => C * Real.exp (-(t * b))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, neg_mul, mul_comm b, mul_zero] using hz.const_mul C
  exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg (f t))
    (eventually_ge_atTop (0 : ℝ) |>.mono h) hlim

omit [NormedSpace ℂ E] [CompleteSpace E] in
public theorem decay_integrable {f : ℝ → E} {C b : ℝ} (hb : 0 < b) (hf : Continuous f)
    (h : ∀ t ≥ 0, ‖f t‖ ≤ C * Real.exp (-(t * b))) : IntegrableOn f (Ioi 0) := by
  have hg : IntegrableOn (fun t : ℝ => Real.exp (-(t * b))) (Ioi 0) := by
    simpa only [neg_mul, mul_comm b] using exp_neg_integrableOn_Ioi 0 hb
  refine (hg.const_mul C).mono' hf.aestronglyMeasurable ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => h t ht.le

private noncomputable def phaseFactor (a t : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * ((a * t : ℝ) : ℂ)))

private theorem phaseFactor_norm (a t : ℝ) : ‖phaseFactor a t‖ = 1 := by
  simp [phaseFactor, Complex.norm_exp, Complex.mul_re]

private theorem phaseFactor_deriv (a t : ℝ) :
    HasDerivAt (phaseFactor a) (-(Complex.I * (a : ℂ)) * phaseFactor a t) t := by
  have ha : HasDerivAt (fun s : ℝ => a * s) a t := by
    simpa [id] using (hasDerivAt_id t).const_mul a
  have hα := (HasDerivAt.const_mul Complex.I ha.ofReal_comp).neg
  have h := (Complex.hasDerivAt_exp _).scomp t hα
  exact h

/-- For a decaying solution, its phase-adjusted derivative integrates to the negative boundary trace. -/
public theorem integrate_dephased {u w : ℝ → E} {a C b : ℝ}
    (hb : 0 < b) (hw : Continuous w)
    (hd : ∀ t, HasDerivAt u ((Complex.I * (a : ℂ)) • u t + w t) t)
    (hu0 : Tendsto u atTop (𝓝 0))
    (hbw : ∀ t ≥ 0, ‖w t‖ ≤ C * Real.exp (-(t * b))) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-(Complex.I * ((a * t : ℝ) : ℂ))) • w t) = -u 0 := by
  have hderiv (t : ℝ) :
      HasDerivAt (fun s => phaseFactor a s • u s) (phaseFactor a t • w t) t := by
    have h := (phaseFactor_deriv a t).smul (hd t)
    convert h using 1
    rw [smul_add, mul_comm (-(Complex.I * (a : ℂ))), mul_smul, mul_neg, neg_smul, mul_smul]
    simp only [mul_smul]
    abel
  have hinteg : IntegrableOn (fun t => phaseFactor a t • w t) (Ioi 0) := by
    have hc : Continuous (phaseFactor a) :=
      continuous_iff_continuousAt.mpr fun t => (phaseFactor_deriv a t).continuousAt
    exact decay_integrable hb (hc.smul hw) fun t ht => by
      simpa only [norm_smul, phaseFactor_norm, one_mul] using hbw t ht
  have ht : Tendsto (fun t => phaseFactor a t • u t) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_smul, phaseFactor_norm, one_mul] using tendsto_zero_iff_norm_tendsto_zero.mp hu0
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hderiv t) hinteg ht
  simpa only [phaseFactor, mul_zero, Complex.ofReal_zero, neg_zero, Complex.exp_zero, one_smul,
    zero_sub] using h

omit [CompleteSpace E] in
/-- Uniform exponential decay gives continuity of the integrated columns. -/
public theorem continuous_integral_decay {A : Type*} [TopologicalSpace A] [FirstCountableTopology A] {a : A}
    {F : A → ℝ → E} {C b : ℝ} (hb : 0 < b)
    (hF : ∀ᶠ x in 𝓝 a, Continuous (F x))
    (hBound : ∀ᶠ x in 𝓝 a, ∀ t ≥ 0, ‖F x t‖ ≤ C * Real.exp (-(t * b)))
    (hAt : ∀ t, ContinuousAt (fun x => F x t) a) :
    ContinuousAt (fun x => ∫ t in Ioi (0 : ℝ), F x t) a := by
  apply continuousAt_of_dominated (bound := fun t => C * Real.exp (-(t * b)))
  · exact hF.mono fun _ h => h.aestronglyMeasurable
  · exact hBound.mono fun _ h => (ae_restrict_mem measurableSet_Ioi).mono fun t ht => h t ht.le
  · have hi := (exp_neg_integrableOn_Ioi 0 hb).const_mul C
    simpa only [neg_mul, mul_comm b] using hi
  · exact Eventually.of_forall hAt

end BoundaryLayers.BallSlope
