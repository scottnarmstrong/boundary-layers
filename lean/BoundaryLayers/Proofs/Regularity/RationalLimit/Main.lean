/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Tail
import BoundaryLayers.Proofs.Regularity.RationalLimit.DirichletTail
import BoundaryLayers.Proofs.Regularity.RationalLimit.NeumannNormalize
import BoundaryLayers.Proofs.Regularity.RationalLimit.NeumannEnergy
import all BoundaryLayers.Proofs.Regularity.RationalLimit.NeumannCompare
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import BoundaryLayers.Proofs.Regularity.RationalLimit.ExactCurrent
import BoundaryLayers.Proofs.Regularity.RationalLimit.Integrability
import BoundaryLayers.Proofs.Regularity.RationalLimit.TailCalculus
import BoundaryLayers.Proofs.Regularity.BallLimit.Bound
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite
import all BoundaryLayers.Proofs.Regularity.Interpolation.Separation

/-! The limits of the layers at rational normals. -/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace BoundaryLayers

namespace RationalLimit

open BallLimit

variable {d m : ℕ}

private theorem neumann_integral_limit {A : Coeff d m} (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell : ℝ} (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    {k : PhaseMode d} (hk : k ≠ 0) {w : Fin d → Fin d → Field d m}
    (hw : ∀ i j, TorusSmooth (w i j)) {v : LiftFunction d m}
    (hv : NeumannLift A (direction k) (liftTangentDatum (direction k) w) v)
    (x : PhaseSeq d (PhaseGrad d m)) (hx : ∀ j, x j = tangentArray (direction k) w j) :
    let n := direction k
    ∀ j : PhaseMode d, Tendsto (fun R : ℕ => ballCurrent L R n x j) atTop
      (𝓝 (x j + phaseSlice (fun θ => vec fun a : Fin d × Fin m =>
        ∫ t in Ioi (0 : ℝ), liftFlux A n v a.1 (θ,t) a.2) j)) := by
  intro n j
  have hn : ‖n‖ = 1 := direction_norm hk
  obtain ⟨r, hop⟩ := operator_zero d
  obtain ⟨M, hM, hbd⟩ := RateCoefficientFinite.proof A r hA
  obtain ⟨_, _, hop⟩ := hop m ell M he.1 hM.le
  obtain ⟨_, hac⟩ := hop A L hA he hbd hL
  have hell : 0 < ell / 2 := by have := he.1; positivity
  obtain ⟨hF, hG, hconv⟩ := neumann_mode_compare L hell hac hA hL hn hw hv x hx j
  obtain ⟨C, κ, hC, hκ, hbound⟩ := neumann_mode_energy L hA he hL hk hw x hx 0
  let F := fun t => phaseRotation n j t • phaseQ A n v t j
  let G := fun R t => phaseRotation n j t • ballNeumannFlux L R n x t j
  have hρ := (continuous_phaseRotation n j).aestronglyMeasurable
    (μ := volume.restrict (Ioi (0 : ℝ)))
  have hfL : MemLp F 2 (volume.restrict (Ioi 0)) :=
    hF.norm.mono' (hρ.smul hF.aestronglyMeasurable)
      (Eventually.of_forall fun t => by simp [F, norm_smul, norm_phaseRotation])
  have hgL (R : ℕ) : MemLp (G R) 2 (volume.restrict (Ioi 0)) :=
    (hG R).norm.mono' (hρ.smul (hG R).aestronglyMeasurable)
      (Eventually.of_forall fun t => by simp [G, norm_smul, norm_phaseRotation])
  have hor (R : ℕ) (s : ℝ) (hs : 0 ≤ s) :
      (∫ t in Ioi s, ‖G R t‖ ^ 2) ≤ C * Real.exp (-(κ * s)) := by
    simpa only [G, norm_smul, norm_phaseRotation, one_mul, pow_zero, inv_one, one_pow, mul_one] using
      hbound R j s hs
  have hdiff : Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖G R t - F t‖ ^ 2) atTop (𝓝 0) := by
    simpa only [G, F, ← smul_sub, norm_smul, norm_phaseRotation, one_mul] using hconv
  obtain ⟨hfi, _, hlim⟩ := tendsto_integral_depth hfL hgL hC hκ hor hdiff
  have h := exact_current_mode hA he hk hv.1 hv.2.1 j hfi
  change (∫ t in Ioi (0 : ℝ), F t) = _ at h
  rw [← h]
  exact hlim.const_add (x j)

private theorem neumann_current_bound {A : Coeff d m}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell : ℝ} (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    {k : PhaseMode d} (hk : k ≠ 0) {w : Fin d → Fin d → Field d m}
    (hw : ∀ i j, TorusSmooth (w i j))
    (x : PhaseSeq d (PhaseGrad d m)) (hx : ∀ j, x j = tangentArray (direction k) w j) (N : ℕ) :
    ∃ B, ∀ (R : ℕ) (c : ℤ), ‖ballCurrent L R (direction k) x (c • k)‖ ≤ B * ((1 + |(c : ℝ)|) ^ N)⁻¹ := by
  let n := direction k
  obtain ⟨Y, hY⟩ := tangent_weighted n hw (N : ℤ)
  obtain ⟨C, κ, hC, hκ, hbound⟩ := neumann_mode_energy L hA he hL hk hw x hx N
  let B := ‖Y‖ + Real.sqrt C / (1 - Real.exp (-(κ / 2)))
  have hden : 0 < 1 - Real.exp (-(κ / 2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hX (j : PhaseMode d) : ‖x j‖ ≤ ‖Y‖ * (wt j ^ N)⁻¹ := by
    have h := lp.norm_apply_le_norm two_ne_zero Y j
    rw [hY j, ← hx j, phaseWeight_one, norm_smul, Real.norm_of_nonneg (by positivity)] at h
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos (wt_pos j) N)).2 (by simpa only [mul_comm] using h)
  obtain ⟨r, hop⟩ := operator_zero d
  obtain ⟨M, hM, hbd⟩ := RateCoefficientFinite.proof A r hA
  obtain ⟨_, _, hop⟩ := hop m ell M he.1 hM.le
  obtain ⟨_, hac⟩ := hop A L hA he hbd hL
  have hell : 0 < ell / 2 := by have := he.1; positivity
  let F := fun R j t => phaseRotation n j t • ballNeumannFlux L R n x t j
  have hf (R : ℕ) (j : PhaseMode d) : MemLp (F R j) 2 (volume.restrict (Ioi 0)) := by
    have hR := (neumann_state_regular L R n hell hac (direction_norm hk) x).2.2
    let E := (arrayExtend (modeBall d R) _).comp (BallExact.finiteOps L R n).flux
    have hE : MemLp (fun t => ballNeumannFlux L R n x t) 2 (volume.restrict (Ioi 0)) :=
      E.comp_memLp' hR
    let P := lp.evalCLM (𝕜 := ℂ) (E := fun _ : PhaseMode d => PhaseGrad d m) (p := 2) j
    have hp : MemLp (fun t => ballNeumannFlux L R n x t j) 2 (volume.restrict (Ioi 0)) :=
      P.comp_memLp' hE
    have hρ := (continuous_phaseRotation n j).aestronglyMeasurable (μ := volume.restrict (Ioi (0 : ℝ)))
    exact hp.norm.mono' (hρ.smul hp.aestronglyMeasurable)
      (Eventually.of_forall fun t => by simp [F, norm_smul, norm_phaseRotation])
  have hI (R : ℕ) (j : PhaseMode d) :
      (∫ t in Ioi (0 : ℝ), ‖F R j t‖) ≤
        (Real.sqrt C / (1 - Real.exp (-(κ / 2)))) * (wt j ^ N)⁻¹ := by
    have hw : 0 ≤ (wt j ^ N)⁻¹ := by positivity
    have hh := (integrable_depth_tail (hf R j) (show 0 ≤ C * (wt j ^ N)⁻¹ ^ 2 by positivity) hκ
      (fun s hs => by simpa only [F, norm_smul, norm_phaseRotation, one_mul] using hbound R j s hs)
      0 le_rfl).2
    simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at hh
    rw [Real.sqrt_mul hC, Real.sqrt_sq hw] at hh
    rw [div_mul_eq_mul_div]
    exact hh
  refine ⟨B, fun R c => ?_⟩
  have hi : ‖ballCurrent L R n x (c • k)‖ ≤ B * (wt (c • k) ^ N)⁻¹ := by
    change ‖x (c • k) + ∫ t in Ioi 0, F R (c • k) t‖ ≤ _
    exact (norm_add_le _ _).trans ((add_le_add (hX (c • k))
      ((norm_integral_le_integral_norm _).trans (hI R (c • k)))).trans_eq (by dsimp [B]; rw [add_mul]))
  have hk_norm := Interpolation.one_le_norm_lattice hk
  have hck : lattice (c • k) = (c : ℝ) • lattice k := by
    apply PiLp.ext
    intro a
    simp [lattice, vec, Pi.smul_apply]
  have hlen : 1 + |(c : ℝ)| ≤ wt (c • k) := by
    change _ ≤ 1 + ‖lattice (c • k)‖
    rw [hck, norm_smul, Real.norm_eq_abs]
    exact add_le_add_right (le_mul_of_one_le_right (abs_nonneg _) hk_norm) _
  exact hi.trans (mul_le_mul_of_nonneg_left
    (inv_anti₀ (pow_pos (by positivity) N) (pow_le_pow_left₀ (by positivity) hlen N)) hB)

end RationalLimit

open RationalLimit

public theorem RegRationalLimit.proof : RegRationalLimit.Stmt := by
  intro D m ell A L k hD _ hA he hL hk
  refine ⟨fun f x hf hx => dirichlet_limit hD L hA he hL hk f hf x hx, ?_⟩
  intro w x hw hx
  obtain ⟨v, hv⟩ := neumann_exists hD L hA he hL hk hw
  refine ⟨v, hv, ?_, ?_, neumann_current_bound L hA he hL hk.1 hw x hx⟩
  · intro i
    exact Eventually.of_forall (exact_current_integrable hA he hk.1 hv.1 hv.2.1 i)
  · intro c
    exact neumann_integral_limit L hA he hL hk.1 hw hv x hx (c • k)

end BoundaryLayers
