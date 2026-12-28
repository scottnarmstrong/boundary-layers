/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Limit
public import BoundaryLayers.Defs.Main.Cones
public import BoundaryLayers.Defs.Kink.Scalar
import all BoundaryLayers.Defs.Phase.Spectrum
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import all BoundaryLayers.Proofs.Regularity.DenseKinks.IdentityLayer
import all BoundaryLayers.Proofs.Regularity.DenseKinks.CellVariation
import all BoundaryLayers.Proofs.Regularity.ConeSum.Current
import all BoundaryLayers.Proofs.Regularity.RationalLayer.Main
import BoundaryLayers.Proofs.Regularity.RationalLimit.PhaseRemoval
import all BoundaryLayers.Proofs.Phase.SignedWeightedBoundaryEnergy.EnergyCore

/-! Identification of the free Neumann current at the identity. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d : ℕ}

/-- At the identity the free part of the total current is its boundary term. -/
public theorem identity_current_slice {k : PhaseMode d} (hk : k ≠ 0)
    {w : Fin d → Fin d → Field d 1} (hw : ∀ i j, TorusSmooth (w i j))
    {J : Point d → Vec (Fin d × Fin 1)}
    (hJ : LayerCurrent (Kink.isotropic (fun _ : Point d => 1)) (direction k) w J)
    (c : ℤ) (hj : project (direction k) (phaseFreq (c • k)) = 0) :
    phaseSlice J (c • k) = tangentArray (direction k) w (c • k) := by
  let A : Coeff d 1 := Kink.isotropic (fun _ => 1)
  let n := direction k
  let j := c • k
  have hA : SmoothCoefficients A := isotropic_smooth ⟨contDiff_const, fun _ _ => rfl⟩
  have he : Elliptic (1 / 2) A := by
    simpa [A, denseCoefficient] using
      (coefficient_elliptic (a := fun _ : Point d => 0) (η := 0) (S := 0)
        (fun _ => by simp) (by norm_num))
  have hn := RationalLimit.direction_norm hk
  obtain ⟨v, hv, hvi, _⟩ := hJ.2
  rw [ConeSum.currentCoefficient hA he hk hn hw hJ hv c]
  apply add_eq_left.mpr
  apply PiLp.ext
  rintro ⟨i, α⟩
  let G : Point d × ℝ → ℝ := fun z => liftDeriv n i v z α
  let F : Point d → ℝ → ℂ := fun θ t => cellCharacter (-j) θ * (G (θ, t) : ℂ)
  obtain ⟨C, p, hp, hB⟩ := RationalLayer.jet_decay hA he hk hn hv.1 hv.2.1 0
  have hnorm (z : Point d × ℝ) (hz : 0 ≤ z.2) : ‖G z‖ ≤ C * Real.exp (-(p * z.2)) := by
    exact (PiLp.norm_apply_le _ α).trans (by simpa only [norm_iteratedFDeriv_zero] using hB i z.1 z.2 hz)
  have hmeas : AEStronglyMeasurable G (cylinderMeasure d) := by
    have hgrad := (hv.1.2.2 i 0).aestronglyMeasurable
    have hgrad' : AEStronglyMeasurable (liftDeriv n i v) (cylinderMeasure d) := by
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using
        ((continuousMultilinearCurryFin0 ℝ (Point d × ℝ) (Value 1)).continuous.comp_aestronglyMeasurable hgrad)
    exact (EuclideanSpace.proj (𝕜 := ℝ) α).continuous.comp_aestronglyMeasurable hgrad'
  have hdom : Integrable (fun z : Point d × ℝ => C * Real.exp (-(p * z.2))) (cylinderMeasure d) := by
    have hi : IntegrableOn (fun t => Real.exp (-(p * t))) (Ioi (0 : ℝ)) := by
      simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 hp
    have hC : Integrable (fun _ : Point d => (1 : ℝ)) (torus d) :=
      RationalLayer.torus_integrable continuous_const (fun _ _ => rfl)
    simpa only [cylinderMeasure, one_mul] using hC.mul_prod (hi.const_mul C)
  have hF : Integrable (Function.uncurry F) (cylinderMeasure d) := by
    refine hdom.mono' ?_ ?_
    · exact ((TorusCharacterCalc.proof d (-j)).1.1.continuous.comp continuous_fst).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas)
    · have hae : ∀ᵐ z ∂cylinderMeasure d, 0 < z.2 :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).2
          (Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hae] with z hz
      change ‖cellCharacter (-j) z.1 * (G z : ℂ)‖ ≤ _
      rw [norm_mul, (TorusCharacterCalc.proof d (-j)).2.1, one_mul, Complex.norm_real]
      exact hnorm z hz.le
  have hslice (t : ℝ) (ht : 0 < t) : ∫ θ, F θ t ∂torus d = 0 := by
    let g : Point d × ℝ → Vec (Fin d × Fin 1) :=
      fun z => vec fun a => liftDeriv n a.1 v z a.2
    have hs := gradientSliceSmooth hv.1 ht.le
    have hsm : TorusSmooth (fun θ => g (θ, t)) := by
      have hc := hs.1.comp (contDiff_id.sub (contDiff_const (c := t • n)))
      refine ⟨?_, fun y z => ?_⟩
      · convert hc using 1
        funext θ
        change g (θ, t) = g (θ - t • n + t • n, t)
        rw [sub_add_cancel]
      · have hp := hs.2 (y - t • n) z
        change g (y + lattice z, t) = g (y, t)
        change g (y - t • n + lattice z + t • n, t) = g (y - t • n + t • n, t) at hp
        convert hp using 2 <;> abel_nf
    have h := RationalLimit.phase_removal hsm n j
    change Complex.exp (-(Complex.I * ((phaseA n j * t : ℝ) : ℂ))) • phaseE n v t j =
      phaseSlice (fun θ => g (θ, t)) j at h
    rw [identity_free_gradient hn hv.1 hv.2.1 hj t ht.le, smul_zero] at h
    exact (congrArg (fun x : PhaseGrad d 1 => x (i, α)) h).symm
  simp only [phaseSlice, vec, PiLp.toLp_apply, PiLp.zero_apply]
  unfold cellCoeff average
  have hpt (θ : Point d) : cellCharacter (-j) θ *
      Complex.ofReal (∫ t in Ioi (0 : ℝ), liftFlux A n v i (θ, t) α) =
      ∫ t in Ioi (0 : ℝ), F θ t := by
    simp only [F, G, identity_flux, ← integral_complex_ofReal, integral_const_mul, A]
  change (∫ θ, cellCharacter (-j) θ *
    Complex.ofReal (∫ t in Ioi (0 : ℝ), liftFlux A n v i (θ, t) α) ∂torus d) = 0
  simp_rw [hpt]
  rw [integral_integral_swap (show Integrable (Function.uncurry F)
    ((torus d).prod (volume.restrict (Ioi (0 : ℝ)))) from hF)]
  exact integral_eq_zero_of_ae (by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact hslice t ht)

end BoundaryLayers.DenseKinks
