/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.DirichletModeData
public import BoundaryLayers.Proofs.Regularity.ConeGreen.SplitPairBound

/-! Depth integrability and convergence of the mixed Dirichlet modes. -/

open Filter MeasureTheory Set
open scoped Topology

namespace BoundaryLayers.ConeGreen

variable {m : ℕ}

public theorem mode_cross_limit
    {u p q : ℝ → PhaseVec (Fin m)} {uR pR qR : ℕ → ℝ → PhaseVec (Fin m)}
    {U P Q B : ℝ} (hU₀ : 0 ≤ U)
    (hU : PotentialDepth u uR U) (hP : SquareDepth p pR P) (hQ : FluxDepth q qR Q B) :
    (IntegrableOn (fun t => inner ℂ (u t + p t) (q t)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), ‖inner ℂ (u t + p t) (q t)‖) ≤ U * Q + P * B) ∧
    (∀ R, IntegrableOn (fun t => inner ℂ (uR R t + pR R t) (qR R t)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), ‖inner ℂ (uR R t + pR R t) (qR R t)‖) ≤ U * Q + P * B) ∧
    Tendsto (fun R => ∫ t in Ioi (0 : ℝ), inner ℂ (uR R t + pR R t) (qR R t)) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), inner ℂ (u t + p t) (q t))) := by
  obtain ⟨e, he, hE⟩ := hU.uniform_limit
  refine ⟨split_pair_integral_bound hU.exact_meas hP.exact_mem hQ.exact_int hQ.exact_mem hU₀
    hU.exact_bound hP.exact_bound hQ.exact_l1 hQ.exact_bound, ?_, ?_⟩
  · exact fun R => split_pair_integral_bound (hU.finite_meas R) (hP.finite_mem R) (hQ.finite_int R)
      (hQ.finite_mem R) hU₀ (hU.finite_bound R) (hP.finite_bound R) (hQ.finite_l1 R) (hQ.finite_bound R)
  · exact tendsto_split_mode_pairing hU.exact_meas hU.finite_meas hQ.exact_int hQ.finite_int
      hP.exact_mem hP.finite_mem hQ.exact_mem hQ.finite_mem hU.exact_bound hU.finite_bound
      he hE hQ.l1_limit hQ.finite_bound hP.square_limit hQ.square_limit

public theorem re_mode_depth {F : ℝ → ℂ} (hF : IntegrableOn F (Ioi 0)) :
    IntegrableOn (fun t => (F t).re) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), ‖(F t).re‖) ≤ ∫ t in Ioi (0 : ℝ), ‖F t‖ := by
  have hi := Complex.reCLM.integrable_comp hF
  exact ⟨hi, integral_mono hi.norm hF.norm fun t => Complex.abs_re_le_norm (F t)⟩

public theorem re_mode_limit {F : ℝ → ℂ} {FR : ℕ → ℝ → ℂ}
    (hF : IntegrableOn F (Ioi 0)) (hFR : ∀ R, IntegrableOn (FR R) (Ioi 0))
    (h : Tendsto (fun R => ∫ t in Ioi (0 : ℝ), FR R t) atTop (𝓝 (∫ t in Ioi (0 : ℝ), F t))) :
    Tendsto (fun R => ∫ t in Ioi (0 : ℝ), (FR R t).re) atTop (𝓝 (∫ t in Ioi (0 : ℝ), (F t).re)) := by
  have hI (g : ℝ → ℂ) (hg : IntegrableOn g (Ioi 0) (volume : Measure ℝ)) :
      (∫ t in Ioi (0 : ℝ), (g t).re) = (∫ t in Ioi (0 : ℝ), g t).re :=
    Complex.reCLM.integral_comp_comm (μ := volume.restrict (Ioi (0 : ℝ))) hg
  simp_rw [hI F hF, fun R => hI (FR R) (hFR R)]
  exact (Complex.continuous_re.tendsto _).comp h

end BoundaryLayers.ConeGreen
