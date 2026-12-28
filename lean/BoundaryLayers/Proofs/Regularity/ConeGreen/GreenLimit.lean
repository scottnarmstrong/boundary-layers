/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.ModeSum
public import BoundaryLayers.Proofs.Regularity.ConeGreen.ExactModePair
public import BoundaryLayers.Defs.Main.ConeTerms
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux
import BoundaryLayers.Proofs.Regularity.RationalLayer.Average
import BoundaryLayers.Proofs.Regularity.RationalLayer.Decay

/-! Integration of the modal representation of the full exact Green form. -/

open Filter MeasureTheory Set
open scoped ContDiff
open scoped Topology

namespace BoundaryLayers.ConeGreen

variable {d m : ℕ}

@[expose] public noncomputable def exactDepthMode (n : Point d) (v : LiftFunction d m)
    (j : PhaseMode d) (t : ℝ) : PhaseVec (Fin m) :=
  (Complex.I * (phaseA n j : ℂ)) • phaseU n v t j - phaseContractCLM n (phaseE n v t j)

@[expose] public noncomputable def exactGreenMode (A : Coeff d m) (n w : Point d)
    (v v' : LiftFunction d m) (j : PhaseMode d) (t : ℝ) : ℝ :=
  (inner ℂ (exactDepthMode n v' j t) (phaseContract w (phaseQ A n v t j))).re +
    (inner ℂ (exactDepthMode n v j t) (phaseContract w (phaseQ (adjoint A) n v' t j))).re

/-- The two mixed Fourier pairings give the integrand of the physical Green form. -/
public theorem exact_green_mode_hasSum {A : Coeff d m} (hA : SmoothCoefficients A)
    (hA' : SmoothCoefficients (adjoint A))
    {n w : Point d} (hn : ‖n‖ = 1) {v v' : LiftFunction d m}
    (hv : LiftClass n v) (hv' : LiftClass n v') {t : ℝ} (ht : 0 < t) :
    HasSum (fun j => exactGreenMode A n w v v' j t)
      (average fun θ =>
        inner ℝ (fderiv ℝ v' (θ, t) (n, 1)) (∑ i, w i • liftFlux A n v i (θ, t)) +
        inner ℝ (∑ i, w i • liftFlux (adjoint A) n v' i (θ, t)) (fderiv ℝ v (θ, t) (n, 1))) := by
  let a := fun θ => inner ℝ (fderiv ℝ v' (θ, t) (n, 1)) (∑ i, w i • liftFlux A n v i (θ, t))
  let b := fun θ => inner ℝ (fderiv ℝ v (θ, t) (n, 1)) (∑ i, w i • liftFlux (adjoint A) n v' i (θ, t))
  have ha := exact_mode_pair_hasSum hA hn hv' hv (w := w) ht
  have hb := exact_mode_pair_hasSum hA' hn hv hv' (w := w) ht
  have hswap : (fun θ => a θ + b θ) =
      (fun θ => inner ℝ (fderiv ℝ v' (θ, t) (n, 1)) (∑ i, w i • liftFlux A n v i (θ, t)) +
        inner ℝ (∑ i, w i • liftFlux (adjoint A) n v' i (θ, t)) (fderiv ℝ v (θ, t) (n, 1))) := by
    funext θ
    dsimp only [a, b]
    rw [real_inner_comm (fderiv ℝ v (θ, t) (n, 1))]
  rw [← hswap]
  have hB : ∀ {u q : LiftFunction d m} {B : Coeff d m}, SmoothCoefficients B →
      LiftClass n u → LiftClass n q →
      Integrable (fun θ => inner ℝ (fderiv ℝ u (θ, t) (n, 1))
        (∑ i, w i • liftFlux B n q i (θ, t))) (torus d) := by
    intro u q B hB hu hq
    have hd := RationalLayer.direction_smooth hu.1 (n, 1)
    have hqS (i : Fin d) := RationalLayer.slice_smooth (TailAux.fluxNear hB hq i)
      (TailAux.fluxPeriodic hB hq i) ht.le
    have hc : Continuous (fun θ => fderiv ℝ u (θ, t) (n, 1)) :=
      continuous_iff_continuousAt.mpr fun θ =>
        (RationalLayer.smoothAt hd (z := (θ, t)) ht.le).continuousAt.comp (f := fun θ : Point d => (θ, t)) (by fun_prop)
    apply RationalLayer.torus_integrable
    · exact hc.inner (continuous_finsetSum _ fun i _ => (hqS i).1.continuous.const_smul (w i))
    · intro θ j
      change inner ℝ (fderiv ℝ u (θ + lattice j, t) (n, 1))
        (∑ i, w i • liftFlux B n q i (θ + lattice j, t)) = _
      rw [show fderiv ℝ u (θ + lattice j, t) (n, 1) = fderiv ℝ u (θ, t) (n, 1) from RationalLayer.direction_periodic hu.2.1 (n, 1) t ht θ j]
      congr 1
      exact Finset.sum_congr rfl fun i _ => congrArg (w i • ·) ((hqS i).2 θ j)
  unfold average at ha hb ⊢
  rw [integral_add (hB hA hv' hv) (hB hA' hv hv')]
  exact ha.add hb

/-- Once the modal errors have a summable depth majorant, their limit is the exact Green form. -/
public theorem dirichlet_green_limit_of_modes {A : Coeff d m} (hA : SmoothCoefficients A)
    (hA' : SmoothCoefficients (adjoint A))
    {n w : Point d} (hn : ‖n‖ = 1) {v v' : LiftFunction d m}
    (hv : LiftClass n v) (hv' : LiftClass n v')
    {g : ℕ → PhaseMode d → ℝ → ℝ} {B : PhaseMode d → ℝ}
    (hi : ∀ j, IntegrableOn (exactGreenMode A n w v v' j) (Ioi 0))
    (hB : Summable B)
    (hgB : ∀ R j, ‖∫ t in Ioi (0 : ℝ), g R j t‖ ≤ B j)
    (heB : ∀ j, (∫ t in Ioi (0 : ℝ), ‖exactGreenMode A n w v v' j t‖) ≤ B j)
    (hg : ∀ j, Tendsto (fun R => ∫ t in Ioi (0 : ℝ), g R j t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), exactGreenMode A n w v v' j t))) :
    Tendsto (fun R => -(∑' j, ∫ t in Ioi (0 : ℝ), g R j t)) atTop
      (𝓝 (layerGreen A n w v v')) := by
  unfold layerGreen
  refine (tendsto_mode_integrals hi hB hgB heB hg ?_).neg
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact exact_green_mode_hasSum hA hA' hn hv hv' ht

end BoundaryLayers.ConeGreen
