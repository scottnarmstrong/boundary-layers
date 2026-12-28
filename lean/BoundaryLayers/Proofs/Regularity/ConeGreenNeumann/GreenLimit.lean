/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.DepthModes
public import BoundaryLayers.Defs.Main.ConeTerms
public import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.FiniteSlope
import BoundaryLayers.Proofs.Regularity.ConeGreen.ExactModePair
import BoundaryLayers.Proofs.Regularity.ConeGreen.FiniteModePair
import BoundaryLayers.Proofs.Regularity.ConeGreen.GreenBound
import all BoundaryLayers.Proofs.Regularity.KernelTools.Synthesis
import BoundaryLayers.Proofs.Regularity.RationalLayer.Average
import BoundaryLayers.Proofs.Regularity.RationalLayer.Decay
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux

/-! Passage from the finite Neumann Green integrals to the exact pole layers. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace BoundaryLayers.ConeGreenNeumann

open Ball BallSlope ConeGreen RationalLimit

variable {D m : ℕ}

variable {k : PhaseMode (D + 1)}
variable {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ]
  PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
variable {x y : PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
variable {F F' : ∀ R, FastFamily (D + 1) m R}

local notation "ν" => direction k
local notation "L'" => ContinuousLinearMap.adjoint L
local notation "J" => (fun R => nonzeroModes (D + 1) R)
local notation "depth" => volume.restrict (Ioi (0 : ℝ))

@[expose] public def finiteGreen (F F' : ∀ R, FastFamily (D + 1) m R)
    (k : PhaseMode (D + 1))
    (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (w : Point (D + 1)) (R : ℕ) : ℂ :=
  -∫ t in Ioi (0 : ℝ), mixedIntegrand (ballOps L R (J R) (direction k))
    (ballOps (ContinuousLinearMap.adjoint L) R (J R) (direction k)) (normalArray w)
    ((F R).state L (direction k) t) ((F' R).state (ContinuousLinearMap.adjoint L) (direction k) t)

private theorem state_continuous (R : ℕ) : Continuous ((F R).state L ν) :=
  continuous_iff_continuousAt.mpr fun t =>
    (evolve_deriv (ballOps L R (J R) (unitNormal ν)).generator ((F R).value ν, (F R).flux ν) t).continuousAt

private theorem finiteGreen_integrable
    (hF : ∀ R, @FastFamily.Valid D m R (F R) k L x)
    (hF' : ∀ R, @FastFamily.Valid D m R (F' R) k L' y)
    (w : Point (D + 1)) (R : ℕ) :
    IntegrableOn (fun t => mixedIntegrand (ballOps L R (J R) ν)
      (ballOps L' R (J R) ν) (normalArray w) ((F R).state L ν t) ((F' R).state L' ν t)) (Ioi 0) := by
  have hd := (hF R).decay ν (Metric.mem_ball_self (hF R).radius_pos)
  have hd' := (hF' R).decay ν (Metric.mem_ball_self (hF' R).radius_pos)
  have hC' : 0 ≤ (F' R).bound ν := by
    have h := (norm_nonneg _).trans (hd' 0 le_rfl)
    simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using h
  refine mixed_integrable_of_bound _ _ _ (state_continuous R) (state_continuous R)
    (inv_pos.mpr (hF R).rate_pos) hC' hd fun t ht => ?_
  exact (hd' t ht).trans (by
    have hex : Real.exp (-(t * (F' R).rate⁻¹)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (inv_nonneg.mpr (hF' R).rate_pos.le)))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hex hC')

private theorem exact_pair_hasSum {A : Coeff (D + 1) m}
    (hA : SmoothCoefficients A) (hA' : SmoothCoefficients (adjoint A))
    (hk : k ≠ 0) {v v' : LiftFunction (D + 1) m} (hv : LiftClass ν v) (hv' : LiftClass ν v')
    (w : Point (D + 1)) {t : ℝ} (ht : 0 < t) :
    HasSum (fun j : PhaseMode (D + 1) =>
      (inner ℂ (exactDepthMode ν v' j t) (phaseContractCLM w (phaseQ A ν v t j))).re +
      (inner ℂ (exactDepthMode ν v j t) (phaseContractCLM w (phaseQ (adjoint A) ν v' t j))).re)
      (average fun θ =>
        inner ℝ (fderiv ℝ v' (θ,t) (ν,1)) (∑ i, w i • liftFlux A ν v i (θ,t)) +
        inner ℝ (∑ i, w i • liftFlux (adjoint A) ν v' i (θ,t)) (fderiv ℝ v (θ,t) (ν,1))) := by
  have hint {B : Coeff (D + 1) m} (hB : SmoothCoefficients B)
      {u z : LiftFunction (D + 1) m} (hu : LiftClass ν u) (hz : LiftClass ν z) :
      Integrable (fun θ => inner ℝ (fderiv ℝ u (θ,t) (ν,1)) (∑ i, w i • liftFlux B ν z i (θ,t)))
        (torus (D + 1)) := by
    have huS := RationalLayer.slice_smooth (TailAux.nearDirection hu.1 (ν,1))
      (TailAux.directionPeriodic hu.1 hu.2.1 (ν,1)) ht.le
    have hzS (i : Fin (D + 1)) := RationalLayer.slice_smooth (TailAux.fluxNear hB hz i)
      (TailAux.fluxPeriodic hB hz i) ht.le
    refine RationalLayer.torus_integrable
      (huS.1.continuous.inner (𝕜 := ℝ) (continuous_finsetSum _ fun i _ =>
        (hzS i).1.continuous.const_smul (w i))) fun θ j => ?_
    exact congrArg₂ (inner ℝ) (huS.2 θ j)
      (Finset.sum_congr rfl fun i _ => congrArg (w i • ·) ((hzS i).2 θ j))
  have h := (exact_mode_pair_hasSum hA (direction_norm hk) hv' hv (w := w) ht).add
    (exact_mode_pair_hasSum hA' (direction_norm hk) hv hv' (w := w) ht)
  let a := fun θ => inner ℝ (fderiv ℝ v' (θ,t) (ν,1)) (∑ i, w i • liftFlux A ν v i (θ,t))
  let b := fun θ => inner ℝ (fderiv ℝ v (θ,t) (ν,1)) (∑ i, w i • liftFlux (adjoint A) ν v' i (θ,t))
  have heq : (fun θ => inner ℝ (∑ i, w i • liftFlux (adjoint A) ν v' i (θ,t))
      (fderiv ℝ v (θ,t) (ν,1))) = b := funext fun _ => real_inner_comm _ _
  change HasSum _ (average (fun θ => a θ + (fun θ => inner ℝ
    (∑ i, w i • liftFlux (adjoint A) ν v' i (θ,t)) (fderiv ℝ v (θ,t) (ν,1))) θ))
  rw [heq]
  change HasSum _ (average a + average b) at h
  unfold average at h ⊢
  rw [integral_add (hint hA hv' hv) (hint hA' hv hv')]
  simpa only [exactDepthMode, phaseContractCLM_apply] using h

private theorem real_integral_eq {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi (0 : ℝ))) :
    (∫ t in Ioi (0 : ℝ), f t).re = ∫ t in Ioi (0 : ℝ), (f t).re :=
  (Complex.reCLM.integral_comp_comm hf).symm

private theorem integral_re_inner {u q : ℝ → PhaseVec (Fin m)}
    (hu : MemLp u 2 depth) (hq : MemLp q 2 depth) :
    IntegrableOn (fun t => (inner ℂ (u t) (q t)).re) (Ioi (0 : ℝ)) ∧
      (∫ t in Ioi (0 : ℝ), ‖(inner ℂ (u t) (q t)).re‖) ≤
        Real.sqrt (squareNorm u) * Real.sqrt (squareNorm q) := by
  have h := square_inner_integral_bound hu hq
  have hi := Complex.reCLM.integrable_comp h.1
  exact ⟨hi, (integral_mono hi.norm h.1.norm (fun t => Complex.abs_re_le_norm _)).trans h.2⟩

private theorem tendsto_real_inner
    {u q : ℝ → PhaseVec (Fin m)} {uR qR : ℕ → ℝ → PhaseVec (Fin m)} {B C : ℝ}
    (hu : SquareModeData u uR B) (hq : SquareModeData q qR C) :
    Tendsto (fun R => ∫ t in Ioi (0 : ℝ), (inner ℂ (uR R t) (qR R t)).re) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), (inner ℂ (u t) (q t)).re)) := by
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_square_depth_pairing
    hu.limit_mem hq.limit_mem hu.finite_mem hq.finite_mem hq.finite_bound hu.error_limit hq.error_limit)
  have hR (R : ℕ) := real_integral_eq (square_inner_integral_bound (hu.finite_mem R) (hq.finite_mem R)).1
  simpa only [Function.comp_def, hR, real_integral_eq (square_inner_integral_bound hu.limit_mem hq.limit_mem).1] using h

private theorem finite_flux_coordinate
    (hF : ∀ R, @FastFamily.Valid D m R (F R) k L x)
    (hk : k ≠ 0) (R : ℕ) (j : modeBall (D + 1) R) (t : ℝ) :
    (ballOps L R (J R) ν).flux ((F R).state L ν t) j = ballNeumannFlux L R ν x t j := by
  have h := (hF R).pole_flux t
  rw [unitNormal_unit (direction_unit hk)] at h
  rw [h, ballNeumannFlux, Ball.extend_apply, dite_eq_left j.2]

private theorem finiteGreen_modes
    (hF : ∀ R, @FastFamily.Valid D m R (F R) k L x)
    (hF' : ∀ R, @FastFamily.Valid D m R (F' R) k L' y)
    {ε M : ℝ} (hε : 0 < ε) (hacc : PhaseAccretive ε M L) (hk : k ≠ 0)
    (w : Point (D + 1)) (R : ℕ)
    (ha : ∀ j, IntegrableOn (fun t =>
      (inner ℂ (finiteDepthMode F' L' k y R j t) (phaseContractCLM w (ballNeumannFlux L R ν x t j))).re +
      (inner ℂ (finiteDepthMode F L k x R j t) (phaseContractCLM w (ballNeumannFlux L' R ν y t j))).re)
      (Ioi (0 : ℝ))) :
    (finiteGreen F F' k L w R).re = -∑' j : PhaseMode (D + 1), ∫ t in Ioi (0 : ℝ),
      (inner ℂ (finiteDepthMode F' L' k y R j t) (phaseContractCLM w (ballNeumannFlux L R ν x t j))).re +
      (inner ℂ (finiteDepthMode F L k x R j t) (phaseContractCLM w (ballNeumannFlux L' R ν y t j))).re := by
  classical
  let a (j : PhaseMode (D + 1)) (t : ℝ) :=
    (inner ℂ (finiteDepthMode F' L' k y R j t) (phaseContractCLM w (ballNeumannFlux L R ν x t j))).re +
    (inner ℂ (finiteDepthMode F L k x R j t) (phaseContractCLM w (ballNeumannFlux L' R ν y t j))).re
  change (finiteGreen F F' k L w R).re = -(∑' j, ∫ t in Ioi (0 : ℝ), a j t)
  have hzero (j : PhaseMode (D + 1)) (hj : j ∉ modeBall (D + 1) R) :
      (∫ t in Ioi (0 : ℝ), a j t) = 0 := by
    have hflux (t : ℝ) : ballNeumannFlux L R ν x t j = 0 := by
      rw [ballNeumannFlux, Ball.extend_apply, dite_eq_right hj]
    have hflux' (t : ℝ) : ballNeumannFlux L' R ν y t j = 0 := by
      rw [ballNeumannFlux, Ball.extend_apply, dite_eq_right hj]
    simp only [a, hflux, hflux', map_zero, inner_zero_right, Complex.zero_re, add_zero, integral_zero]
  rw [tsum_eq_sum (s := modeBall (D + 1) R) hzero, finiteGreen, Complex.neg_re,
    real_integral_eq (finiteGreen_integrable hF hF' w R)]
  congr 1
  have hpoint (t : ℝ) :
      (mixedIntegrand (ballOps L R (J R) ν) (ballOps L' R (J R) ν) (normalArray w)
        ((F R).state L ν t) ((F' R).state L' ν t)).re =
      ∑ j : modeBall (D + 1) R, a j t := by
    rw [finite_mixed_modes]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← finiteDepthMode_eq hF hε hacc hk R j t,
      ← finiteDepthMode_eq hF' hε (accretive_adjoint L hacc) hk R j t,
      finite_flux_coordinate hF hk R j t, finite_flux_coordinate hF' hk R j t]
    simp only [a, phaseContractCLM_apply]
  simp_rw [hpoint]
  have hi (j : modeBall (D + 1) R) : Integrable (a j.val) depth := ha j.val
  rw [integral_finsetSum Finset.univ (fun j _ => hi j)]
  exact (modeBall (D + 1) R).sum_coe_sort (fun j : PhaseMode (D + 1) => ∫ t in Ioi (0 : ℝ), a j t)

/-- The Green contribution of the two fast pole states converges to the exact layer Green form. -/
public theorem finiteGreen_tendsto {A : Coeff (D + 1) m}
    {ell ε M : ℝ} (hε : 0 < ε) (hacc : PhaseAccretive ε M L)
    (hA : SmoothCoefficients A) (hA' : SmoothCoefficients (adjoint A))
    (he : Elliptic ell A) (he' : Elliptic ell (adjoint A))
    (hL : PhaseKernelRep A 1 0 L) (hL' : PhaseKernelRep (adjoint A) 1 0 L')
    (hk : k ≠ 0) {g g' : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m}
    (hg : ∀ i j, TorusSmooth (g i j)) (hg' : ∀ i j, TorusSmooth (g' i j))
    {v v' : LiftFunction (D + 1) m}
    (hv : NeumannLift A ν (liftTangentDatum ν g) v)
    (hv' : NeumannLift (adjoint A) ν (liftTangentDatum ν g') v')
    (hx : ∀ j, x j = tangentArray ν g j) (hy : ∀ j, y j = tangentArray ν g' j)
    (hF : ∀ R, @FastFamily.Valid D m R (F R) k L x)
    (hF' : ∀ R, @FastFamily.Valid D m R (F' R) k L' y) (w : Point (D + 1)) :
    Tendsto (fun R => (finiteGreen F F' k L w R).re) atTop (𝓝 (layerGreen A ν w v v')) := by
  let N := (D + 1) + 2
  let weight (j : PhaseMode (D + 1)) := 1 + ‖lattice j‖
  let u := fun j => exactDepthMode ν v j
  let u' := fun j => exactDepthMode ν v' j
  let q := fun j t => phaseContractCLM w (phaseQ A ν v t j)
  let q' := fun j t => phaseContractCLM w (phaseQ (adjoint A) ν v' t j)
  let uR := fun R j => finiteDepthMode F L k x R j
  let uR' := fun R j => finiteDepthMode F' L' k y R j
  let qR := fun R j t => phaseContractCLM w (ballNeumannFlux L R ν x t j)
  let qR' := fun R j t => phaseContractCLM w (ballNeumannFlux L' R ν y t j)
  obtain ⟨B, _, hU⟩ := fixed_depth_square_data hε hacc hA he hL hk hg hv hx hF
  obtain ⟨B', _, hU'⟩ := fixed_depth_square_data hε (accretive_adjoint L hacc) hA' he' hL' hk hg' hv' hy hF'
  obtain ⟨C, _, hQ⟩ := contracted_flux_data L hε hacc hA he hL hk hg hv x hx w (N + 1)
  obtain ⟨C', _, hQ'⟩ := contracted_flux_data L' hε (accretive_adjoint L hacc) hA' he' hL' hk hg' hv' y hy w (N + 1)
  let a R j t := (inner ℂ (uR' R j t) (qR R j t)).re + (inner ℂ (uR R j t) (qR' R j t)).re
  let b j t := (inner ℂ (u' j t) (q j t)).re + (inner ℂ (u j t) (q' j t)).re
  let K j := (B' * weight j) * (C * (weight j ^ (N + 1))⁻¹) +
    (B * weight j) * (C' * (weight j ^ (N + 1))⁻¹)
  have hK : Summable K := by
    have hs : Summable (fun j : PhaseMode (D + 1) => (weight j ^ N)⁻¹) :=
      KernelTools.summable_weight_inv (D + 1)
    refine (hs.mul_left (B' * C + B * C')).congr fun j => ?_
    have hw : weight j ≠ 0 := by dsimp [weight]; positivity
    dsimp only [K]
    rw [pow_succ]
    generalize hz : weight j ^ N = z
    have hz' : z ≠ 0 := hz ▸ pow_ne_zero _ hw
    field_simp [hw, hz']; ring
  have ha₁ (R j) := integral_re_inner ((hU' j).finite_mem R) ((hQ j).finite_mem R)
  have ha₂ (R j) := integral_re_inner ((hU j).finite_mem R) ((hQ' j).finite_mem R)
  have hb₁ (j) := integral_re_inner (hU' j).limit_mem (hQ j).limit_mem
  have hb₂ (j) := integral_re_inner (hU j).limit_mem (hQ' j).limit_mem
  have ha (R j) : IntegrableOn (a R j) (Ioi 0) := (ha₁ R j).1.add (ha₂ R j).1
  have hb (j) : IntegrableOn (b j) (Ioi 0) := (hb₁ j).1.add (hb₂ j).1
  have haB (R j) : ‖∫ t in Ioi (0 : ℝ), a R j t‖ ≤ K j := by
    unfold a
    rw [integral_add (ha₁ R j).1 (ha₂ R j).1]
    apply (norm_add_le _ _).trans
    exact add_le_add
      ((norm_integral_le_integral_norm _).trans ((ha₁ R j).2.trans
        (mul_le_mul ((hU' j).finite_bound R) ((hQ j).finite_bound R) (Real.sqrt_nonneg _)
          ((Real.sqrt_nonneg _).trans ((hU' j).finite_bound R)))))
      ((norm_integral_le_integral_norm _).trans ((ha₂ R j).2.trans
        (mul_le_mul ((hU j).finite_bound R) ((hQ' j).finite_bound R) (Real.sqrt_nonneg _)
          ((Real.sqrt_nonneg _).trans ((hU j).finite_bound R)))))
  have hbB (j) : (∫ t in Ioi (0 : ℝ), ‖b j t‖) ≤ K j := by
    calc
      _ ≤ ∫ t in Ioi (0 : ℝ), ‖(inner ℂ (u' j t) (q j t)).re‖ + ‖(inner ℂ (u j t) (q' j t)).re‖ :=
        integral_mono (hb j).norm ((hb₁ j).1.norm.add (hb₂ j).1.norm) fun t => norm_add_le _ _
      _ ≤ _ := by
        rw [integral_add (hb₁ j).1.norm (hb₂ j).1.norm]
        exact add_le_add
          ((hb₁ j).2.trans (mul_le_mul (hU' j).limit_bound (hQ j).limit_bound (Real.sqrt_nonneg _)
            ((Real.sqrt_nonneg _).trans (hU' j).limit_bound)))
          ((hb₂ j).2.trans (mul_le_mul (hU j).limit_bound (hQ' j).limit_bound (Real.sqrt_nonneg _)
            ((Real.sqrt_nonneg _).trans (hU j).limit_bound)))
  have hl (j) : Tendsto (fun R => ∫ t in Ioi (0 : ℝ), a R j t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), b j t)) := by
    have h := (tendsto_real_inner (hU' j) (hQ j)).add (tendsto_real_inner (hU j) (hQ' j))
    rw [show (∫ t in Ioi (0 : ℝ), b j t) = _ from integral_add (hb₁ j).1 (hb₂ j).1]
    refine h.congr fun R => ?_
    exact (integral_add (ha₁ R j).1 (ha₂ R j).1).symm
  have hsum := tendsto_mode_integrals hb hK haB hbB hl
    ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono
      (fun t ht => exact_pair_hasSum hA hA' hk hv.1 hv'.1 w ht))
  exact hsum.neg.congr fun R => (finiteGreen_modes hF hF' hε hacc hk w R (ha R)).symm

end BoundaryLayers.ConeGreenNeumann
