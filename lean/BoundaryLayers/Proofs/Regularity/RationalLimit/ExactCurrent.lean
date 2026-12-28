/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Tail
public import BoundaryLayers.Proofs.Regularity.RationalLimit.TailCalculus
import BoundaryLayers.Proofs.Data.AmbientComparisonEquationAndForcingBounds.Calculus
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import BoundaryLayers.Proofs.Regularity.RationalLimit.PhaseRemoval
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite
import all BoundaryLayers.Proofs.Regularity.RationalLayer.Main
import all BoundaryLayers.Proofs.Expansion.Decay.FreePart
import all BoundaryLayers.Proofs.Lift.MainFamilies.MainFamilies
import all BoundaryLayers.Proofs.Lift.TailEnergy.TailAux

/-! Fourier coefficients of the exact depth-integrated current. -/

open MeasureTheory Set Filter

noncomputable section

namespace BoundaryLayers.RationalLimit

variable {d m : ℕ}

public theorem exact_current_integrable {A : Coeff d m} {ell : ℝ}
    (hA : SmoothCoefficients A) (he : Elliptic ell A) {k : PhaseMode d} (hk : k ≠ 0)
    {v : LiftFunction d m} (hv : LiftClass (direction k) v) (heq : LiftEquation A (direction k) v) :
    ∀ i θ, IntegrableOn (fun t => liftFlux A (direction k) v i (θ,t)) (Ioi 0) := by
  obtain ⟨hi, _⟩ := RationalLayer.flux_integral hA he hk hv heq
  intro i θ
  let P : Vec (Fin d × Fin m) →L[ℝ] Value m :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun α => EuclideanSpace.proj (i,α))
  have h : (fun t => P (RationalLayer.fluxVector A (direction k) v t θ)) =
      fun t => liftFlux A (direction k) v i (θ,t) := by
    funext t
    apply PiLp.ext
    intro α
    rfl
  rw [← h]
  exact P.integrable_comp (hi θ)

public theorem exact_current_mode {A : Coeff d m} {ell : ℝ}
    (hA : SmoothCoefficients A) (he : Elliptic ell A) {k : PhaseMode d} (hk : k ≠ 0)
    {v : LiftFunction d m} (hv : LiftClass (direction k) v) (heq : LiftEquation A (direction k) v)
    (j : PhaseMode d)
    (hI : IntegrableOn (fun t => phaseRotation (direction k) j t • phaseQ A (direction k) v t j) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), phaseRotation (direction k) j t • phaseQ A (direction k) v t j) =
      phaseSlice (fun θ => vec fun a : Fin d × Fin m =>
        ∫ t in Ioi (0 : ℝ), liftFlux A (direction k) v a.1 (θ,t) a.2) j := by
  let n := direction k
  have hn := direction_norm hk
  obtain ⟨C, c, hc, hd⟩ := RationalLayer.jet_decay hA he hk hn hv heq 0
  obtain ⟨M, hM, hb⟩ := RateCoefficientFinite.proof A 0 hA
  let J := fun z => vec fun a : Fin d × Fin m => liftFlux A n v a.1 z a.2
  have hv' : DataComparisonAux.CylinderSmooth v := ⟨hv.1, hv.2.1⟩
  have hf (i : Fin d) := DataComparisonAux.flux_smooth hA n hv' i
  have hJs : SmoothNear (cylinder d) J := by
    classical
    choose U hU hsub hsm using fun i => (hf i).smooth
    refine ⟨⋂ i, U i, isOpen_iInter_of_finite hU, fun z hz => mem_iInter.mpr fun i => hsub i hz, ?_⟩
    apply (contDiffOn_piLp 2).mpr
    intro a
    exact (EuclideanSpace.proj (𝕜 := ℝ) a.2).contDiff.comp_contDiffOn
      ((hsm a.1).mono (iInter_subset U a.1))
  have hJp : ∀ t ≥ 0, Periodic (fun θ => J (θ,t)) := by
    intro t ht θ l
    apply PiLp.ext
    intro a
    exact congrArg (fun u : Value m => u a.2) ((hf a.1).periodic t ht θ l)
  have hrota (t : ℝ) (ht : 0 ≤ t) :
      phaseRotation n j t • phaseQ A n v t j = phaseSlice (fun θ => J (θ,t)) j :=
    phase_removal (RationalLayer.slice_smooth hJs hJp ht) n j
  apply PiLp.ext
  intro a
  let P := PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin d × Fin m => ℂ) a
  have hP := P.integral_comp_comm hI
  change P (∫ t in Ioi (0 : ℝ), phaseRotation n j t • phaseQ A n v t j) = _
  rw [← hP]
  let G := fun z : Point d × ℝ => cellCharacter (-j) z.1 * (liftFlux A n v a.1 z a.2 : ℂ)
  have heq' : (fun t => P (phaseRotation n j t • phaseQ A n v t j)) =ᵐ[volume.restrict (Ioi 0)]
      fun t => ∫ θ, G (θ,t) ∂torus d := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    rw [hrota t ht.le]
    rfl
  rw [integral_congr_ae heq']
  let B := (d : ℝ) * m * M * max C 0
  have hFi : Integrable G (cylinderMeasure d) := by
    let : IsFiniteMeasure (torus d) := ⟨by rw [(TorusQuotientMeasure.proof d).2]; simp⟩
    have hI := (integrable_const (1 : ℝ) (μ := torus d)).mul_prod
      (((exp_neg_integrableOn_Ioi 0 hc).const_mul B) :
        Integrable (fun t => B * Real.exp (-c * t)) (volume.restrict (Ioi 0)))
    have hbound : Integrable (fun z : Point d × ℝ => B * Real.exp (-c * z.2)) (cylinderMeasure d) := by
      simpa only [one_mul, cylinderMeasure] using hI
    have hG : SmoothNear (cylinder d) G := by
      obtain ⟨O, hO, hsub, hsm⟩ := (hf a.1).smooth
      refine ⟨O, hO, hsub, ?_⟩
      exact ((TorusCharacterCalc.proof d (-j)).1.1.comp contDiff_fst).contDiffOn.mul
        (Complex.ofRealCLM.contDiff.comp_contDiffOn
          ((EuclideanSpace.proj (𝕜 := ℝ) a.2).contDiff.comp_contDiffOn hsm))
    refine hbound.mono' (measurable_near hG) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi)] with z hz
    have hz' : 0 ≤ z.2 := hz.le
    have hfB : ‖liftFlux A n v a.1 z a.2‖ ≤ B * Real.exp (-(c * z.2)) := by
      have hG (i : Fin d) : ‖liftDeriv n i v z‖ ≤ max C 0 * Real.exp (-(c * z.2)) := by
        have hh : ‖liftDeriv n i v z‖ ≤ C * Real.exp (-(c * z.2)) := by
          simpa only [norm_iteratedFDeriv_zero] using hd i z.1 z.2 hz'
        exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      change ‖∑ i, ∑ β, A (z.1 - z.2 • n) a.1 i a.2 β * liftDeriv n i v z β‖ ≤ _
      refine (norm_sum_le _ _).trans ?_
      have heach (i : Fin d) : ‖∑ β, A (z.1 - z.2 • n) a.1 i a.2 β * liftDeriv n i v z β‖ ≤
          ∑ _ : Fin m, M * (max C 0 * Real.exp (-(c * z.2))) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
        rw [norm_mul]
        exact mul_le_mul (TailAux.coefficient_pointwise hA hb _ a.1 i a.2 β)
          ((PiLp.norm_apply_le _ β).trans (hG i)) (norm_nonneg _) hM.le
      refine (Finset.sum_le_sum fun i _ => heach i).trans ?_
      simp [B, mul_assoc, mul_left_comm]
    have hchar : ‖cellCharacter (-j) z.1‖ = 1 := by
      rw [Decay.character_real, Complex.norm_exp]
      simp
    change ‖cellCharacter (-j) z.1 * (liftFlux A n v a.1 z a.2 : ℂ)‖ ≤ B * Real.exp (-c * z.2)
    rw [norm_mul, hchar, one_mul, Complex.norm_real]
    simpa only [neg_mul] using hfB
  have hswap := integral_integral_swap (f := fun t θ => G (θ,t)) hFi.swap
  rw [hswap]
  change (∫ θ, (∫ t in Ioi (0 : ℝ), G (θ,t)) ∂torus d) =
    ∫ θ, cellCharacter (-j) θ * ((∫ t in Ioi (0 : ℝ), liftFlux A n v a.1 (θ,t) a.2 : ℝ) : ℂ) ∂torus d
  apply integral_congr_ae
  exact Eventually.of_forall fun θ => by
    have hi := (EuclideanSpace.proj (𝕜 := ℝ) a.2).integrable_comp (exact_current_integrable hA he hk hv heq a.1 θ)
    change (∫ t in Ioi 0, cellCharacter (-j) θ * (liftFlux A n v a.1 (θ,t) a.2 : ℂ)) = _
    rw [integral_const_mul]
    exact congrArg (fun q : ℂ => cellCharacter (-j) θ * q) (Complex.ofRealCLM.integral_comp_comm hi)

end BoundaryLayers.RationalLimit
