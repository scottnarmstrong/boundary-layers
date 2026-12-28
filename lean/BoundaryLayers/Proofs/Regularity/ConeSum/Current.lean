/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Cones
import BoundaryLayers.Proofs.Regularity.ConeSum.Energies
import BoundaryLayers.Proofs.Regularity.Ball.Modes
import BoundaryLayers.Proofs.Cell.Fourier.Main
import all BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import BoundaryLayers.Proofs.Regularity.RationalLayer.Average
import BoundaryLayers.Proofs.Regularity.RationalLayer.Unique
import all BoundaryLayers.Proofs.Regularity.RationalLayer.Main
public import BoundaryLayers.Statements.Regularity.Tail
public import BoundaryLayers.Statements.Regularity.Limit
import BoundaryLayers.Proofs.Regularity.Series.CapGeometry

/-! Testing the rational total current at a slow frequency. -/

noncomputable section

open MeasureTheory Set Filter Topology

namespace BoundaryLayers.ConeSum

variable {d m : ℕ}

private theorem character_plane (k : PhaseMode d) (c : ℤ) {θ θ' : Point d}
    (h : inner ℝ (direction k) θ = inner ℝ (direction k) θ') :
    cellCharacter (-(c • k)) θ = cellCharacter (-(c • k)) θ' := by
  rw [cellCharacter_exp, cellCharacter_exp]
  have hL : ∀ x : Point d, inner ℝ (lattice k) x =
      ‖lattice k‖ * inner ℝ (direction k) x := by
    intro x
    by_cases hz : lattice k = 0
    · simp [hz, direction]
    · rw [direction, real_inner_smul_left, ← mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_mul]
  simp only [cellSymbol, Ball.lattice_neg, lattice_smul_int, inner_neg_left, real_inner_smul_left, hL, h]

private theorem test_plane (k : PhaseMode d) (c : ℤ) (R : ℂ →L[ℝ] ℝ) :
    PlaneFunction (direction k) (fun θ => R (cellCharacter (-(c • k)) θ)) :=
  ⟨⟨R.contDiff.comp ((TorusCharacterCalc.proof d (-(c • k))).1.1),
      fun θ j => congrArg R ((TorusCharacterCalc.proof d (-(c • k))).1.2 θ j)⟩,
    fun _ _ h => congrArg R (character_plane k c h)⟩

private theorem character_integrable {f : Point d → ℝ} (hf : Integrable f (torus d))
    (j : PhaseMode d) : Integrable (fun θ => cellCharacter j θ * (f θ : ℂ)) (torus d) := by
  have hchar := ((TorusCharacterCalc.proof d j).1.1.continuous).aestronglyMeasurable
    (μ := torus d)
  refine hf.norm.mono' (hchar.mul (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)) ?_
  exact Eventually.of_forall fun θ => by
    simp only [norm_mul, Complex.norm_real]
    rw [(TorusCharacterCalc.proof d j).2.1 θ, one_mul, Real.norm_eq_abs]

/-- The plane-function tests determine the Fourier coefficients at every slow mode. -/
public theorem slowCoefficients {ι : Type} [Fintype ι] (k : PhaseMode d)
    {J F : Point d → Vec ι}
    (hJ : Integrable J (torus d)) (hF : Integrable F (torus d))
    (hmean : ∀ ψ : Point d → ℝ, PlaneFunction (direction k) ψ →
      average (fun θ => ψ θ • J θ) = average (fun θ => ψ θ • F θ)) (c : ℤ) :
    phaseSlice J (c • k) = phaseSlice F (c • k) := by
  apply PiLp.ext
  intro a
  let p : Vec ι →L[ℝ] ℝ := EuclideanSpace.proj a
  have hJp : Integrable (fun θ => J θ a) (torus d) := p.integrable_comp hJ
  have hFp : Integrable (fun θ => F θ a) (torus d) := p.integrable_comp hF
  let ch : Point d → ℂ := cellCharacter (-(c • k))
  have hnorm (θ : Point d) : ‖ch θ‖ = 1 := (TorusCharacterCalc.proof d (-(c • k))).2.1 θ
  have hbound (R : ℂ →L[ℝ] ℝ) (hR : ‖R‖ ≤ 1) (f : Point d → Vec ι) (hf : Integrable f (torus d)) :
      Integrable (fun θ => R (ch θ) • f θ) (torus d) := by
    have hM := (test_plane k c R).1.1.continuous.aestronglyMeasurable (μ := torus d)
    refine hf.norm.mono' (hM.smul hf.aestronglyMeasurable) (Eventually.of_forall fun θ => ?_)
    rw [norm_smul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact (R.le_opNorm _).trans (by simpa only [hnorm, mul_one] using hR)
  have hmean' (R : ℂ →L[ℝ] ℝ) (hR : ‖R‖ ≤ 1) :
      (∫ θ, R (ch θ) * J θ a ∂torus d) = ∫ θ, R (ch θ) * F θ a ∂torus d := by
    have h := congrArg p (hmean _ (test_plane k c R))
    unfold average at h
    rw [← p.integral_comp_comm (hbound R hR J hJ), ← p.integral_comp_comm (hbound R hR F hF)] at h
    simp only [map_smul, smul_eq_mul] at h
    exact h
  change cellCoeff (fun θ => (J θ a : ℂ)) (c • k) = cellCoeff (fun θ => (F θ a : ℂ)) (c • k)
  have hJc := character_integrable hJp (-(c • k))
  have hFc := character_integrable hFp (-(c • k))
  have hR : ‖Complex.reCLM‖ ≤ 1 :=
    Complex.reCLM.opNorm_le_bound zero_le_one fun z => by
      simpa only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_re_le_norm z
  have hI : ‖Complex.imCLM‖ ≤ 1 :=
    Complex.imCLM.opNorm_le_bound zero_le_one fun z => by
      simpa only [Complex.imCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_im_le_norm z
  apply Complex.ext
  · change RCLike.re (∫ θ, ch θ * (J θ a : ℂ) ∂torus d) =
        RCLike.re (∫ θ, ch θ * (F θ a : ℂ) ∂torus d)
    rw [← integral_re hJc, ← integral_re hFc]
    simpa [ch, Complex.mul_re] using hmean' Complex.reCLM hR
  · change RCLike.im (∫ θ, ch θ * (J θ a : ℂ) ∂torus d) =
        RCLike.im (∫ θ, ch θ * (F θ a : ℂ) ∂torus d)
    rw [← integral_im hJc, ← integral_im hFc]
    simpa [ch, Complex.mul_im] using hmean' Complex.imCLM hI

private theorem phaseSlice_add {ι : Type} [Fintype ι] {f g : Point d → Vec ι}
    (hf : Integrable f (torus d)) (hg : Integrable g (torus d)) (j : PhaseMode d) :
    phaseSlice (fun θ => f θ + g θ) j = phaseSlice f j + phaseSlice g j := by
  apply PiLp.ext
  intro a
  change cellCoeff (fun θ => ((f θ + g θ) a : ℂ)) j =
    cellCoeff (fun θ => (f θ a : ℂ)) j + cellCoeff (fun θ => (g θ a : ℂ)) j
  simp only [cellCoeff, average, PiLp.add_apply, Complex.ofReal_add, mul_add]
  exact integral_add
    (character_integrable ((EuclideanSpace.proj (𝕜 := ℝ) a).integrable_comp hf) _)
    (character_integrable ((EuclideanSpace.proj (𝕜 := ℝ) a).integrable_comp hg) _)

private theorem phaseSlice_boundaryCurrent (ν : Point d) {w : Fin d → Fin d → Field d m}
    (hw : ∀ i j, TorusSmooth (w i j)) (k : PhaseMode d) :
    phaseSlice (boundaryCurrent ν w) k = tangentArray ν w k := by
  apply PiLp.ext
  intro a
  have hi (i j : Fin d) :
      Integrable (fun θ => cellCharacter (-k) θ * (w i j θ a.2 : ℂ)) (torus d) :=
    character_integrable ((EuclideanSpace.proj (𝕜 := ℝ) a.2).integrable_comp
      (RationalLayer.torus_integrable (hw i j).1.continuous (hw i j).2)) _
  simp only [phaseSlice, boundaryCurrent, tangentArray, phaseNormal, cellCoeff, average,
    vec, WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  have hterm (i j : Fin d) (θ : Point d) :
      cellCharacter (-k) θ * ((tangent ν i j a.1 : ℂ) * (w i j θ a.2 : ℂ)) =
      (tangent ν i j a.1 : ℂ) * (cellCharacter (-k) θ * (w i j θ a.2 : ℂ)) := by ring
  simp only [hterm]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi i j).const_mul _]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => (hi i j).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

open RationalLayer in
private theorem currentCoefficient {A : Coeff d m} {ell : ℝ}
    (hA : SmoothCoefficients A) (he : Elliptic ell A) {k : PhaseMode d}
    (hk : k ≠ 0) (hn : ‖direction k‖ = 1)
    {w : Fin d → Fin d → Field d m} (hw : ∀ i j, TorusSmooth (w i j))
    {J : Point d → Vec (Fin d × Fin m)} (hJ : LayerCurrent A (direction k) w J)
    {v : LiftFunction d m} (hv : NeumannLift A (direction k) (liftTangentDatum (direction k) w) v)
    (c : ℤ) :
    phaseSlice J (c • k) = tangentArray (direction k) w (c • k) +
      phaseSlice (fun θ => vec fun a : Fin d × Fin m =>
        ∫ t in Ioi (0 : ℝ), liftFlux A (direction k) v a.1 (θ, t) a.2) (c • k) := by
  obtain ⟨hp, v', hv', _, hmean⟩ := hJ
  have huv := neumannLift_unique hA he hn hv' hv
  have hflux (θ : Point d) (t : ℝ) (ht : 0 < t) (i : Fin d) :
      liftFlux A (direction k) v' i (θ, t) = liftFlux A (direction k) v i (θ, t) := by
    have h : v' =ᶠ[𝓝 (θ, t)] v := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
        (show (0 : ℝ) < (θ, t).2 from ht)] with z hz
      exact huv hz.le
    simp only [liftFlux, liftDeriv, h.fderiv_eq]
  let F : Point d → Vec (Fin d × Fin m) :=
    fun θ => ∫ t in Ioi (0 : ℝ), fluxVector A (direction k) v t θ
  obtain ⟨hi, hF⟩ := flux_integral hA he hk hv.1 hv.2.1
  have hFi := torus_integrable hF.1.continuous hF.2
  have hb := boundaryCurrent_smooth (direction k) hw
  have hbi := torus_integrable hb.1.continuous hb.2
  have hcomp (θ : Point d) :
      (vec fun a : Fin d × Fin m => ∫ t in Ioi (0 : ℝ), liftFlux A (direction k) v a.1 (θ, t) a.2) = F θ := by
    apply PiLp.ext
    intro a
    exact (EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm (hi θ)
  have hcomp' (θ : Point d) :
      (vec fun a : Fin d × Fin m => ∫ t in Ioi (0 : ℝ), liftFlux A (direction k) v' a.1 (θ, t) a.2) = F θ := by
    rw [← hcomp θ]
    apply PiLp.ext
    intro a
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht =>
      congrArg (fun x : Value m => x a.2) (hflux θ t ht a.1)
  have htest (ψ : Point d → ℝ) (hψ : PlaneFunction (direction k) ψ) :
      average (fun θ => ψ θ • J θ) = average (fun θ => ψ θ • (boundaryCurrent (direction k) w θ + F θ)) := by
    simpa only [hcomp'] using hmean ψ hψ
  have hh := slowCoefficients k (torus_integrable hp.1.1.continuous hp.1.2) (hbi.add hFi) htest c
  change phaseSlice J (c • k) =
    phaseSlice (fun θ => boundaryCurrent (direction k) w θ + F θ) (c • k) at hh
  rw [phaseSlice_add hbi hFi, phaseSlice_boundaryCurrent _ hw] at hh
  simpa only [hcomp] using hh

/-- The exact current coefficients are the limits of the finite ones. -/
public theorem currentLimit {D m : ℕ} {ell : ℝ}
    (h2 : RegRationalLimit.Stmt) (hD : 1 ≤ D)
    {A : Coeff (D + 1) m} (hA : SmoothCoefficients A) (he : Elliptic ell A)
    {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
    (hL : PhaseKernelRep A 1 0 L) {k : PhaseMode (D + 1)} (hk : PrimitiveVector k)
    {w : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m} (hw : ∀ i j, TorusSmooth (w i j))
    {J : Point (D + 1) → Vec (Fin (D + 1) × Fin m)} (hJ : LayerCurrent A (direction k) w J)
    {x : PhaseSeq (D + 1) (PhaseGrad (D + 1) m)} (hx : ∀ j, x j = tangentArray (direction k) w j) :
    (∀ c : ℤ, Tendsto (fun R => ballCurrent L R (direction k) x (c • k)) atTop
      (𝓝 (phaseSlice J (c • k)))) ∧
    ∀ N : ℕ, ∃ C, ∀ R (c : ℤ), ‖ballCurrent L R (direction k) x (c • k)‖ ≤ C * ((1 + |(c : ℝ)|) ^ N)⁻¹ := by
  obtain ⟨v, hv, _, hlim, hb⟩ := (h2 D m ell A L k hD he.1 hA he hL hk).2 w x hw hx
  refine ⟨fun c => ?_, hb⟩
  rw [currentCoefficient hA he hk.1 (Series.norm_direction hk) hw hJ hv c, ← hx]
  exact hlim c

end BoundaryLayers.ConeSum
