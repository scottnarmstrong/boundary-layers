/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.WeakSphereDatum
public import BoundaryLayers.Proofs.Regularity.DenseKinks.NeumannDense
public import BoundaryLayers.Statements.Main.Structure
import BoundaryLayers.Proofs.Regularity.Charts.Main
import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import BoundaryLayers.Proofs.Main.Lipschitz.Assembly
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite
import BoundaryLayers.Proofs.Bdry.DirichletAndNeumannReductionsBeforeAveraging.Pairing

/-! The bounded weak datum associated to the Lipschitz Neumann array. -/

open MeasureTheory Set
open scoped NNReal

noncomputable section

namespace BoundaryLayers.DenseKinks

private theorem diophantine_not_rational {d : ℕ} {Ω : Domain d} {x : Point d}
    (h : Diophantine (Ω.normal x)) : ¬ RationalNormal Ω x := by
  rintro ⟨k, hk, hn⟩
  obtain ⟨_, κ, hκ, hP⟩ := h
  have hfreq := hP k hk.1
  have hz : project (direction k) (lattice k) = 0 := by
    have hproj : project (direction k) (phaseFreq k) = 0 := by
      have hf := BallSlope.slow_frequency 1 hk.1
      rw [one_smul, Int.cast_one, one_smul] at hf
      rw [hf]
      simp [project, real_inner_smul_right, RationalLimit.direction_norm hk.1]
    have hscale : project (direction k) (phaseFreq k) =
        (2 * Real.pi) • project (direction k) (lattice k) := by
      rw [phaseFreq]
      simp [project, real_inner_smul_right, smul_sub, smul_smul, mul_comm]
    rw [hscale, smul_eq_zero] at hproj
    exact hproj.resolve_left (by positivity)
  rw [hn, hz, norm_zero] at hfreq
  have hn₀ := Ball.lattice_norm_ge hk.1
  exact (not_le_of_gt (show 0 < κ * ‖lattice k‖ ^ (-2 : ℝ) by positivity)) hfreq

public theorem dense_neumann_weak
    (hdiff : Regularity.Differentiable.Stmt) {D : ℕ} (hD : 1 ≤ D)
    {a : Point (D + 1) → ℝ} {u : Point (D + 1)} {η ell : ℝ}
    {Ω : Domain (D + 1)} (hball : Ω.interior = Metric.ball 0 1)
    (he : Elliptic ell (denseCoefficient a η)) (ha : TorusSmooth a)
    {χ χstar : Corrector (D + 1) 1} {H : Tensor (D + 1) 1}
    (hc : HasCells (denseCoefficient a η) χ χstar H)
    {g : Point (D + 1) → Vec (NeumannIndex (D + 1) 1)}
    (hgN : NeumannData Ω (denseCoefficient a η) H χstar (denseNeumann a u) g) :
    ∃ h, WeakTangentialDatum Ω g h := by
  have hd : 2 ≤ D + 1 := by omega
  have hs := coefficient_smooth ha η
  have hg := neumann_input_smooth ha u
  obtain ⟨r, hr⟩ := Lipschitz.Neumann.proof (D + 1) hd
  obtain ⟨M, _, hM⟩ := RateCoefficientFinite.proof (denseCoefficient a η) r hs
  obtain ⟨B, _, hB⟩ := hr 1 one_pos Ω ell M
  obtain ⟨_, _, v, hvae, _, hvLip⟩ := hB _ _ χ χstar H g he hs hM hg hc hgN
  let C : ℝ≥0 := Real.toNNReal (B * rmsC1 Ω (denseNeumann a u))
  have hvL : LipschitzOnWith C v (boundary Ω) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [dist_eq_norm]
      exact (hvLip x hx y hy).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  have hv : ContinuousDatum Ω g v := ⟨hvL.continuousOn, hvae⟩
  obtain ⟨w, hw, hdiff⟩ := (hdiff D 1 hD one_pos).2 Ω ell
    (denseCoefficient a η) (denseNeumann a u) χ χstar H g he hs hg hc hgN
  have hvw := (RegCharts.proof D Ω hD).2.2 _ g v w hv hw
  apply weak_sphere_datum hd hball hvL hvae
  filter_upwards [BdryError.boundaryAE Ω, hgN.2.1] with x hx hDio
  exact (hdiff x hx (diophantine_not_rational hDio)).congr hvw (hvw hx)

end BoundaryLayers.DenseKinks
