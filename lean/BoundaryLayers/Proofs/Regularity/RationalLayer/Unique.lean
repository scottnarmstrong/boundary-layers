/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Lift.Energy
public import BoundaryLayers.Defs.Lift.Boundary
import BoundaryLayers.Proofs.Lift.VariationalTests.Assembly
import BoundaryLayers.Proofs.Lift.EnergyCore.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import all BoundaryLayers.Proofs.Lift.VariationalTests.VariationalTests

/-! Uniqueness of the layers for every unit normal, rational or not. For the problem with prescribed flux
the free waves in the modes parallel to the normal are excluded by the square integrability of the phase derivatives
and the zero mean of the trace. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- Two layers with the same unit normal and the same boundary values agree on the cylinder. -/
public theorem dirichletLift_unique {A : Coeff d m} {ell : ℝ} (hA : SmoothCoefficients A) (he : Elliptic ell A)
    {n : Point d} (hn : ‖n‖ = 1) {f : Field d m} {u v : LiftFunction d m}
    (hu : DirichletLift A n f u) (hv : DirichletLift A n f v) : EqOn u v (cylinder d) := by
  let G : Fin d → LiftFunction d m := fun _ => 0
  have hF {w} (hw : DirichletLift A n f w) : LiftForced .dirichlet A n f G w := by
    refine ⟨zero_flux_data, hw.1, ?_, hw.2.2⟩
    intro θ t ht
    have h : (fun i => liftDeriv n i (fun z => liftFlux A n w i z - G i z) (θ, t)) =
        fun i => liftDeriv n i (liftFlux A n w i) (θ, t) := by
      funext i
      simp [G]
    rw [h]
    exact hw.2.1 θ t ht
  exact LiftForcedUnique.proof d m A ell hA he .dirichlet n hn (by simp) f G u v (hF hu) (hF hv)

/-- The difference of two layers with the same flux has vanishing lifted gradient. -/
private theorem conormal_gradient_zero {A : Coeff d m} {ell : ℝ} (hA : SmoothCoefficients A) (he : Elliptic ell A)
    {n : Point d} (hn : ‖n‖ = 1) {b : Field d m} {u v : LiftFunction d m}
    (hu : NeumannLift A n b u) (hv : NeumannLift A n b v) :
    ∀ i θ t, 0 ≤ t → liftDeriv n i (u - v) (θ, t) = 0 := by
  have hw := class_sub hu.1 hv.1
  obtain ⟨hf, hspace⟩ := LiftEnergyMembership.proof d m .conormal n hn (u - v) hw (by simp)
  have hfsub i (z : CArg d) (hz : 0 ≤ z.2) :
      liftFlux A n (u - v) i z = liftFlux A n u i z - liftFlux A n v i z := by
    refine PiLp.ext fun α => ?_
    simp only [liftFlux, vec, WithLp.ofLp_toLp, liftDeriv_sub hu.1.1 hv.1.1 n _ hz, Pi.sub_apply,
      PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hs (x : LiftFunction d m) (hx : LiftClass n x) (i : Fin d) :
      SmoothNear (cylinder d) (liftFlux A n x i) :=
    smooth_applied hA (fun j => (gradient_data hx j).1) n i
  have hg0 : MemLp (liftStack (fun _ : Fin d => (0 : LiftFunction d m))) 2 (cylinderMeasure d) :=
    stack_memLp (fun _ => MemLp.zero)
  have hflux : (fun i z => vec fun α => liftAct A n (liftStack (fun i => liftDeriv n i (u - v))) z (i, α) -
      (0 : LiftFunction d m) z α) = liftFlux A n (u - v) := by
    funext i z
    exact PiLp.ext fun α => sub_zero _
  have hst := (LiftEnergyStrong.proof d m .conormal A n hA hn _ (fun i => liftDeriv n i (u - v))
    zero_flux_data (gradient_data hw) hg0 hf hspace).2
  have hmatch : LiftEnergyEq .conormal A n (hg0.toLp _) (hf.toLp _) := by
    apply hst
    rw [hflux]
    constructor
    · intro θ t ht
      have hd i : liftDeriv n i (liftFlux A n (u - v) i) (θ, t) =
          liftDeriv n i (liftFlux A n u i) (θ, t) - liftDeriv n i (liftFlux A n v i) (θ, t) := by
        have heq : liftFlux A n (u - v) i =ᶠ[𝓝 (θ, t)] (liftFlux A n u i - liftFlux A n v i) := by
          filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds ht] with z hz
          exact hfsub i z (le_of_lt hz)
        unfold liftDeriv
        rw [heq.fderiv_eq, fderiv_sub ((smoothAt (hs u hu.1 i) (z := (θ, t)) ht.le).differentiableAt (by simp))
          ((smoothAt (hs v hv.1 i) (z := (θ, t)) ht.le).differentiableAt (by simp))]
        rfl
      simp only [hd, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr ((hu.2.1 θ t ht).trans (hv.2.1 θ t ht).symm)
    · intro _ θ
      simp only [hfsub _ (θ, 0) le_rfl, smul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr ((hu.2.2.2.2.2.2 θ).trans (hv.2.2.2.2.2.2 θ).symm)
  have hgzero : hg0.toLp _ = 0 := MemLp.toLp_zero _
  rw [hgzero] at hmatch
  obtain ⟨W, _, hnorm, huniq⟩ := LiftEnergySolve.proof d m .conormal A ell hA he n 0
  have hz : hf.toLp _ = 0 := (huniq _ hmatch).trans (norm_eq_zero.mp (le_antisymm
    (by simpa using hnorm) (norm_nonneg _)))
  intro i
  refine periodic_cylinder_zero_of_ae (fun z hz =>
    (smoothAt (gradient_data hw i).1 hz).continuousAt.continuousWithinAt) (gradient_data hw i).2.1 ?_
  filter_upwards [hf.coeFn_toLp, Lp.coeFn_zero (E := Vec (Fin d × Fin m))
    (p := 2) (μ := cylinderMeasure d)] with z he hzero
  rw [hz, hzero] at he
  exact PiLp.ext fun α => congrArg (fun y : Vec (Fin d × Fin m) => y (i, α)) he.symm

/-- Two layers with the same unit normal and the same prescribed flux agree on the cylinder. -/
public theorem neumannLift_unique {A : Coeff d m} {ell : ℝ} (hA : SmoothCoefficients A) (he : Elliptic ell A)
    {n : Point d} (hn : ‖n‖ = 1) {b : Field d m} {u v : LiftFunction d m}
    (hu : NeumannLift A n b u) (hv : NeumannLift A n b v) : EqOn u v (cylinder d) := by
  have hw := class_sub hu.1 hv.1
  have hgrad := conormal_gradient_zero hA he hn hu hv
  have hdepth (θ : Point d) (t : ℝ) (ht : 0 ≤ t) : (u - v) (θ, t) = (u - v) (θ, 0) :=
    slice_eq_of_zero_gradient (v := u - v) hn hw.1 hgrad θ ht
  have hphase (i : Fin d) : ∀ θ t, 0 ≤ t → fderiv ℝ (u - v) (θ, t) (basis i, 0) = 0 := by
    have hconst (θ : Point d) (t : ℝ) (ht : 0 ≤ t) :
        fderiv ℝ (u - v) (θ, t) (basis i, 0) = fderiv ℝ (u - v) (θ, 0) (basis i, 0) := by
      rw [← phase_fderiv hw.1 θ (basis i) ht, ← phase_fderiv hw.1 θ (basis i) le_rfl]
      have h : (fun x => (u - v) (x, t)) = fun x => (u - v) (x, 0) := funext fun x => hdepth x t ht
      rw [h]
    have hL : MemLp (fun z => fderiv ℝ (u - v) z (basis i, 0)) 2 (cylinderMeasure d) := by
      refine MemLp.ae_eq ?_ ((hu.2.2.2.1 i).sub (hv.2.2.2.1 i))
      filter_upwards [depth_ae (d := d)] with z hz
      rw [Pi.sub_apply, fderiv_sub ((smoothAt hu.1.1 hz.le).differentiableAt (by simp))
        ((smoothAt hv.1.1 hz.le).differentiableAt (by simp))]
      rfl
    have hsq := (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).1 hL
    have hzero : ∀ᵐ θ ∂torus d, fderiv ℝ (u - v) (θ, 0) (basis i, 0) = 0 := by
      filter_upwards [hsq.prod_right_ae] with θ hθ
      have h : Integrable (fun _ : ℝ => ‖fderiv ℝ (u - v) (θ, 0) (basis i, 0)‖ ^ 2)
          (volume.restrict (Ioi 0)) := by
        refine hθ.congr ?_
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
        rw [hconst θ t (le_of_lt ht)]
      rcases integrable_const_iff.1 h with h | h
      · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
      · have := h.measure_univ_lt_top
        rw [Measure.restrict_apply_univ, Real.volume_Ioi] at this
        exact absurd this (lt_irrefl _)
    refine periodic_cylinder_zero_of_ae
      (fun z hz => (smoothAt (smoothDirection hw.1 _) hz).continuousAt.continuousWithinAt)
      (periodicDirection hw.1 hw.2.1 _) ?_
    have hae : ∀ᵐ z : CArg d ∂cylinderMeasure d, fderiv ℝ (u - v) (z.1, 0) (basis i, 0) = 0 :=
      Measure.quasiMeasurePreserving_fst.ae hzero
    filter_upwards [hae, depth_ae (d := d)] with z hz ht
    change fderiv ℝ (u - v) (z.1, z.2) (basis i, 0) = 0
    rw [hconst z.1 z.2 ht.le, hz]
  have hslice := slice_smooth hw.1 hw.2.1 (le_refl (0 : ℝ))
  have hfd (θ : Point d) : fderiv ℝ (fun x => (u - v) (x, 0)) θ = 0 := by
    refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun i => ?_)
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact (phase_fderiv hw.1 θ (basis i) le_rfl).trans (hphase i θ 0 le_rfl)
  have hc (θ : Point d) : (u - v) (θ, 0) = (u - v) (0, 0) :=
    is_const_of_fderiv_eq_zero (hslice.1.differentiable (by simp)) hfd θ 0
  have hmean : (u - v) (0, 0) = 0 := by
    obtain ⟨hui, hua, _⟩ := hu.2.2.2.2
    obtain ⟨hvi, hva, _⟩ := hv.2.2.2.2
    have h : (∫ θ, (u - v) (θ, 0) ∂torus d) = 0 := by
      unfold average at hua hva
      change (∫ θ, u (θ, 0) - v (θ, 0) ∂torus d) = 0
      rw [integral_sub hui hvi, hua, hva, sub_zero]
    have h1 : (torus d) univ = 1 := (TorusQuotientMeasure.proof d).2
    rw [show (fun θ => (u - v) (θ, 0)) = fun _ => (u - v) (0, 0) from funext hc, integral_const,
      measureReal_def, h1, ENNReal.toReal_one, one_smul] at h
    exact h
  rintro ⟨θ, t⟩ ht
  apply sub_eq_zero.mp
  change (u - v) (θ, t) = 0
  rw [hdepth θ t ht, hc, hmean]

end BoundaryLayers
