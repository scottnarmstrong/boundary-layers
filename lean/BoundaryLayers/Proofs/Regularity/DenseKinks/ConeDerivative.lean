/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Points
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Analyticity of the differentiated scalar cone. -/

open Filter
open scoped Topology

noncomputable section

namespace BoundaryLayers.DenseKinks

private theorem analytic_sqrt_at {F : ℝ → ℝ} {η : ℝ} (hF : AnalyticAt ℝ F η)
    (hpos : 0 < F η) : AnalyticAt ℝ (fun t => √(F t)) η := by
  have h := (analyticAt_const (v := (1 / 2 : ℝ))).mul (hF.log hpos)
  have hEa : AnalyticAt ℝ Real.exp ((1 / 2 : ℝ) * Real.log (F η)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.exp_analytic (𝕂 := ℝ) _
  have hE := hEa.comp (f := fun t => (1 / 2 : ℝ) * Real.log (F t)) h
  apply hE.congr
  filter_upwards [hF.continuousAt.tendsto.eventually (lt_mem_nhds hpos)] with t ht
  rw [Function.comp_apply, Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, mul_comm]

/-- The spatial directional derivative of a quadratic numerator divided by the
positive square root of a quadratic form is analytic in the parameter. -/
public theorem analytic_frozen_cone_derivative {Q dQ R dR : ℝ → ℝ} {η : ℝ}
    (hQ : AnalyticAt ℝ Q η) (hdQ : AnalyticAt ℝ dQ η)
    (hR : AnalyticAt ℝ R η) (hdR : AnalyticAt ℝ dR η) (hpos : 0 < R η) :
    AnalyticAt ℝ (fun t => dQ t / √(R t) - Q t * dR t / (2 * √(R t) ^ 3)) η := by
  have hs := analytic_sqrt_at hR hpos
  have hspos := Real.sqrt_pos.2 hpos
  have hn : (2 : ℝ) * √(R η) ^ 3 ≠ 0 := by positivity
  exact (hdQ.div hs hspos.ne').sub
    ((hQ.mul hdR).div ((analyticAt_const (v := (2 : ℝ))).mul (hs.pow 3)) hn)

/-- At a parameter where the numerator and its spatial derivatives vanish,
the parameters in the effective symbol contribute only their values. -/
public theorem frozen_cone_first_variation {Q dQ R dR : ℝ → ℝ} {q q' : ℝ}
    (hQ : HasDerivAt Q q 0) (hdQ : HasDerivAt dQ q' 0)
    (hR : DifferentiableAt ℝ R 0) (hdR : DifferentiableAt ℝ dR 0)
    (hQ₀ : Q 0 = 0) (hdQ₀ : dQ 0 = 0) (hpos : 0 < R 0) :
    HasDerivAt (fun t => dQ t / √(R t) - Q t * dR t / (2 * √(R t) ^ 3))
      (q' / √(R 0) - q * dR 0 / (2 * √(R 0) ^ 3)) 0 := by
  have hs := hR.hasDerivAt.sqrt hpos.ne'
  have hspos := Real.sqrt_pos.2 hpos
  have hn : (2 : ℝ) * √(R 0) ^ 3 ≠ 0 := by positivity
  have h := (hdQ.div hs hspos.ne').sub
    ((hQ.mul hdR.hasDerivAt).div ((hs.pow 3).const_mul 2) hn)
  apply h.congr_deriv
  simp only [Pi.pow_apply, Pi.mul_apply, hQ₀, hdQ₀, zero_mul, add_zero, sub_zero]
  field_simp

/-- Along a spatial line, the positive scalar cone quotient has its usual
derivative. -/
public theorem cone_quotient_hasDerivAt {Q R : ℝ → ℝ} {q r t : ℝ}
    (hQ : HasDerivAt Q q t) (hR : HasDerivAt R r t) (hpos : 0 < R t) :
    HasDerivAt (fun s => Q s / √(R s))
      (q / √(R t) - Q t * r / (2 * √(R t) ^ 3)) t := by
  have hspos := Real.sqrt_pos.2 hpos
  apply (hQ.div (hR.sqrt hpos.ne') hspos.ne').congr_deriv
  field_simp

end BoundaryLayers.DenseKinks
