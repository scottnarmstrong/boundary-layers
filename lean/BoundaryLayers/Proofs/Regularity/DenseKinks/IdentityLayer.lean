/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.Setup
public import BoundaryLayers.Defs.Phase.Layer
import BoundaryLayers.Proofs.Regularity.RationalLimit.Spectra
import BoundaryLayers.Proofs.Regularity.RationalLimit.PhaseRemoval
import all BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import all BoundaryLayers.Proofs.Regularity.BallExact.Exact

/-! The free Dirichlet modes at the identity coefficient. -/

open Set Filter
open scoped Topology

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d : ℕ}

private theorem identity_flux (n : Point d) (v : LiftFunction d 1) (i : Fin d)
    (z : Point d × ℝ) :
    liftFlux (Kink.isotropic (fun _ : Point d => 1)) n v i z = liftDeriv n i v z := by
  apply PiLp.ext
  intro β
  simp only [liftFlux, vec, PiLp.toLp_apply, Fin.sum_univ_one, Kink.isotropic,
    one_smul, Matrix.ite_apply, Matrix.zero_apply]
  rw [Finset.sum_eq_single i]
  · have hβ : β = 0 := Subsingleton.elim _ _
    subst β
    simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- At the identity the Fourier coefficient of flux is that of the projected gradient. -/
private theorem identity_phaseQ (n : Point d) (v : LiftFunction d 1) (t : ℝ) :
    phaseQ (Kink.isotropic (fun _ : Point d => 1)) n v t = phaseE n v t := by
  simp only [phaseQ, phaseE, identity_flux]

private theorem identity_free_deriv {n : Point d} (hn : ‖n‖ = 1)
    {v : LiftFunction d 1} (hv : LiftClass n v)
    (he : LiftEquation (Kink.isotropic (fun _ : Point d => 1)) n v)
    {j : PhaseMode d} (hj : project n (phaseFreq j) = 0) :
    ∀ t ≥ 0, HasDerivAt (fun s => phaseU n v s j)
      ((Complex.I * (phaseA n j : ℂ)) • phaseU n v t j) t := by
  let A : Coeff d 1 := Kink.isotropic (fun _ => 1)
  have hA : SmoothCoefficients A :=
    isotropic_smooth ⟨contDiff_const, fun _ _ => rfl⟩
  obtain ⟨hu, _, hgrad, _⟩ := PhaseMovingCalculus.proof A n v hA hn hv he j
  intro t ht
  have hzero := RationalLimit.free_conormal hA hv he hj t ht
  change phaseContract n (phaseQ _ n v t j) = 0 at hzero
  dsimp only at hgrad
  rw [identity_phaseQ, hgrad t ht] at hzero
  rw [← phaseContractCLM_apply, map_sub, map_smul,
    phaseContractCLM_apply, phaseContractCLM_apply, BallExact.contract_normal,
    BallExact.contract_normal, smul_smul, real_inner_self_eq_norm_sq,
    hn, one_pow, Complex.ofReal_one, one_smul] at hzero
  obtain ⟨U, hU, hsub, hs⟩ := hu
  have hd := (hs.contDiffAt (hU.mem_nhds (hsub ht))).differentiableAt (by simp)
  exact hd.hasDerivAt.congr_deriv (sub_eq_zero.mp hzero).symm

/-- The dephased free Dirichlet mode is constant at the identity coefficient. -/
public theorem identity_free_mode {n : Point d} (hn : ‖n‖ = 1)
    {v : LiftFunction d 1} (hv : LiftClass n v)
    (he : LiftEquation (Kink.isotropic (fun _ : Point d => 1)) n v)
    {j : PhaseMode d} (hj : project n (phaseFreq j) = 0) {t : ℝ} (ht : 0 ≤ t) :
    Complex.exp (-(Complex.I * ((phaseA n j * t : ℝ) : ℂ))) • phaseU n v t j =
      phaseU n v 0 j := by
  let b := Complex.I * (phaseA n j : ℂ)
  let ρ := fun s : ℝ => Complex.exp (-b * (s : ℂ))
  let W := fun s => ρ s • phaseU n v s j
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt W 0 s := by
    have hρ : HasDerivAt ρ (ρ s * -b) s := by
      simpa only [ρ, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-b)).cexp
    refine (hρ.smul (identity_free_deriv hn hv he hj s hs)).congr_deriv ?_
    change ρ s • (b • phaseU n v s j) + (ρ s * -b) • phaseU n v s j = 0
    rw [smul_smul, mul_neg, neg_smul, add_neg_cancel]
  have hd0 : EqOn W (fun _ => W 1) (Ioi 0) := by
    intro s hs
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi _).isPreconnected
      (fun r hr => (hd r (le_of_lt hr)).differentiableAt.differentiableWithinAt)
      (fun r hr => (hd r (le_of_lt hr)).deriv) hs (by norm_num)
  have hcont : ContinuousOn W (Ici 0) := fun s hs =>
    (hd s hs).continuousAt.continuousWithinAt
  have hconst := EqOn.of_subset_closure hd0 hcont continuousOn_const Ioi_subset_Ici_self
    (by rw [closure_Ioi])
  have ht0 := (hconst ht).trans (hconst (show (0 : ℝ) ∈ Ici 0 from le_rfl)).symm
  simpa [W, ρ, b, mul_assoc] using ht0

/-- Free modes retain the prescribed Dirichlet coefficients at every depth. -/
public theorem identity_free_slice {n : Point d} (hn : ‖n‖ = 1)
    {v : LiftFunction d 1} {f : Field d 1}
    (hv : DirichletLift (Kink.isotropic (fun _ : Point d => 1)) n f v)
    {j : PhaseMode d} (hj : project n (phaseFreq j) = 0) {t : ℝ} (ht : 0 ≤ t) :
    phaseSlice (fun θ => v (θ, t)) j = phaseSlice f j := by
  have hs : TorusSmooth (fun θ => v (θ, t)) := by
    refine ⟨?_, hv.1.2.1 t ht⟩
    obtain ⟨U, hU, hu, hV⟩ := hv.1.1
    exact contDiffOn_univ.mp (hV.comp ((contDiff_id.prodMk contDiff_const).contDiffOn)
      (fun y _ => hu (show (y, t) ∈ cylinder d from ht)))
  rw [← RationalLimit.phase_removal hs n j]
  change Complex.exp (-(Complex.I * ((phaseA n j * t : ℝ) : ℂ))) • phaseU n v t j = _
  rw [identity_free_mode hn hv.1 hv.2.1 hj ht]
  unfold phaseU phaseMoving
  simp only [zero_smul, add_zero, hv.2.2]

/-- The projected gradient has no parallel mode at the identity. -/
public theorem identity_free_gradient {n : Point d} (hn : ‖n‖ = 1)
    {v : LiftFunction d 1} (hv : LiftClass n v)
    (he : LiftEquation (Kink.isotropic (fun _ : Point d => 1)) n v)
    {j : PhaseMode d} (hj : project n (phaseFreq j) = 0) (t : ℝ) (ht : 0 ≤ t) :
    phaseE n v t j = 0 := by
  let A : Coeff d 1 := Kink.isotropic (fun _ => 1)
  have hA : SmoothCoefficients A := isotropic_smooth ⟨contDiff_const, fun _ _ => rfl⟩
  obtain ⟨_, _, hg, _⟩ := PhaseMovingCalculus.proof A n v hA hn hv he j
  have hf : phaseFreq j = phaseA n j • n := sub_eq_zero.mp hj
  have hder := (identity_free_deriv hn hv he hj t ht).deriv
  have hg' : phaseE n v t j = Complex.I • phaseNormal (phaseFreq j) (phaseU n v t j) -
      phaseNormal n (deriv (fun s => phaseU n v s j) t) := hg t ht
  rw [hg', hder]
  apply sub_eq_zero.mpr
  rw [hf]
  apply PiLp.ext
  intro i
  simp only [phaseNormal, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

end BoundaryLayers.DenseKinks
