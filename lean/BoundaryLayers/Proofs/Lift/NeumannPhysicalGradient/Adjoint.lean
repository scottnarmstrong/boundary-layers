/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Lip.Dual
public import BoundaryLayers.Statements.Found.Solvability
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Smooth dipole transfer on the half-space, PROOF §§3.3 and 7.2;
SZ17 L1330–1368. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.NeumannGradient

variable {d m : ℕ}

public theorem gradContinuousOn {U : Set (Point d)} {u : Field d m}
    (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) : ContinuousOn (gradVec u) U := by
  have hg : ContDiffOn ℝ ∞ (gradVec u) U := by
    apply contDiffOn_euclidean.2
    rintro ⟨i, α⟩
    exact contDiffOn_euclidean.1
      ((hu.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const) α
  exact hg.continuousOn

private theorem eqOnExterior {F : Type*} [TopologicalSpace F] [T2Space F]
    {D S : Set (Point d)} (hD : IsOpen D) (hS : IsClosed S) {v u : Point d → F}
    (hv : ContinuousOn v (closure D \ S)) (hu : ContinuousOn u (closure D \ S))
    (he : v =ᵐ[volume.restrict (D \ S)] u) : EqOn v u (closure D \ S) := by
  have hsub : D \ S ⊆ closure D \ S := sdiff_subset_sdiff_left subset_closure
  have hclosure : closure D \ S ⊆ closure (D \ S) := by
    intro x hx
    rw [mem_closure_iff]
    intro U hU hxU
    obtain ⟨y, hyU, hyD⟩ := mem_closure_iff.mp hx.1
      (U ∩ Sᶜ) (hU.inter hS.isOpen_compl) ⟨hxU, hx.2⟩
    exact ⟨y, hyU.1, hyD, hyU.2⟩
  have hEq := Measure.eqOn_open_of_ae_eq he (hD.sdiff hS) (hv.mono hsub) (hu.mono hsub)
  exact hEq.of_subset_closure hv hu hsub hclosure

/-- Smooth the adjoint from its energy gradient. The gradient estimates pass
to the smooth solution by continuity on the exterior of the source ball.
Then integrate this very gradient to one common constant. -/
public theorem halfSpaceDipole
    (hdip : LipDipoleGradient.Stmt) (hdecay : LipDecayToConstant.Stmt)
    (hsolve : SmoothEnergySolution.Stmt)
    (d : ℕ) (hd : 2 ≤ d) (m : ℕ) {ell M : ℝ} (hell : 0 < ell) (hM : 0 ≤ M) :
    ∃ ρ K C : ℝ, 0 < ρ ∧ 4 ≤ K ∧ 0 < C ∧
      ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A →
        CoefficientBound (2 * d + 6) M A →
      ∀ (n p : Point d) (a r : ℝ), ‖n‖ = 1 → p ∈ halfSpace n a →
        0 < r → r ≤ ρ → Metric.ball p r ⊆ halfSpace n a →
      ∀ G : FluxField d m, ContDiff ℝ ∞ G → HasCompactSupport G →
        tsupport G ⊆ Metric.ball p r →
        let D := halfSpace n a
        ∃ w : Field d m, SmoothNear (closure D) w ∧
          EqOn (ellipticOp (adjoint A) w) (fun x => -fluxDiv G x) D ∧
          HasBoundaryCondition .conormal (frontier D) (fun _ => n) (adjoint A) w 0 ∧
          ∀ y ∈ closure D, K * r ≤ dist p y →
            ‖w y‖ ≤ C * (dist p y) ^ (1 - (d : ℝ)) * normLp 1 (volume.restrict D) G ∧
            ‖gradVec w y‖ ≤ C * (dist p y) ^ (-(d : ℝ)) * normLp 1 (volume.restrict D) G := by
  obtain ⟨Ω, _⟩ := UnitBallDomain.proof d hd
  obtain ⟨L, hL, hLip⟩ := hdip Ω hd m ell M hell hM
  obtain ⟨ρ, K, P, hρ, hK, hP, hdec⟩ := hdecay Ω hd
  let C := max L (P * L)
  refine ⟨ρ, K, C, hρ, hK, (hL.trans_le (le_max_left _ _)), ?_⟩
  intro A he hA hAb n p a r hn hp hr hrρ hrD G hG hGc hGs D
  have hclass : InDomainClass Ω D (fun _ => n) :=
    Or.inr (Or.inl ⟨n, hn, a, rfl, fun _ _ => rfl⟩)
  have hD : IsOpen D := isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hper : oscillating A 1 = A := by
    funext x
    change A ((1 : ℝ)⁻¹ • x) = A x
    rw [inv_one, one_smul]
  have hrange : D = Ω.interior ∨ D = univ ∨ ∃ ν b, ‖ν‖ = 1 ∧ D = halfSpace ν b :=
    Or.inr (Or.inr ⟨n, a, hn, rfl⟩)
  have hzero : EqOn G 0 (D \ Metric.ball p r) :=
    fun _ hx => image_eq_zero_of_notMem_tsupport (fun ht => hx.2 (hGs ht))
  obtain ⟨u, W, ⟨_, hW, hu, hug⟩, _, _, hfar⟩ :=
    hLip A he hA hAb D (fun _ => n) hclass p r 1 G (subset_closure hp) hr one_pos
      (hG.continuous.memLp_of_hasCompactSupport hGc) hzero
  rw [hper] at hW
  have heB := (CellAdjointCoefficients.proof d m ell A).1 he
  have hsB : SmoothCoeffNear (closure D) (adjoint A) :=
    fun i j α β => ⟨univ, isOpen_univ, subset_univ _, (hA.2 j i β α).contDiffOn⟩
  obtain ⟨v, hvs, _, hvg, hvop, hvbc, _⟩ :=
    hsolve Ω D (fun _ => n) hd hclass .conormal p r ell (adjoint A) 0 G W
      (subset_closure hp) (fun h => nomatch h) hr heB hsB
      ⟨univ, isOpen_univ, subset_univ _, contDiff_const.contDiffOn⟩
      (fun _ _ => rfl) ⟨univ, isOpen_univ, subset_univ _, hG.contDiffOn⟩
      (fun _ => by simp) hW
  obtain ⟨U, hU, hUset, huU⟩ := hu
  obtain ⟨V, hV, hVset, hvV⟩ := hvs
  have hvout : gradVec v =ᵐ[volume.restrict (D \ Metric.closedBall p r)] W :=
    ae_restrict_of_ae_restrict_of_subset sdiff_subset hvg
  have hgrad := eqOnExterior hD (S := Metric.closedBall p r) Metric.isClosed_closedBall
    ((gradContinuousOn hV hvV).mono (sdiff_subset.trans hVset))
    ((gradContinuousOn hU huU).mono hUset)
    (hvout.trans hug.symm)
  have hvfar : ∀ y ∈ closure D, 4 * r ≤ dist p y →
      ‖gradVec v y‖ ≤ (L * normLp 1 (volume.restrict D) G) * dist p y ^ (-(d : ℝ)) := by
    intro y hy hyr
    have hyout : y ∈ closure D \ Metric.closedBall p r := ⟨hy, fun hb => by
      have hle := Metric.mem_closedBall'.mp hb
      linarith⟩
    have hrad : LipRadius D (dist p y) :=
      ⟨by linarith, Or.inr (Or.inr ⟨n, a, hn, rfl⟩)⟩
    rw [hgrad hyout]
    exact (hfar y hy hyr (Or.inl hrad)).trans_eq (by ring)
  obtain ⟨z, _, hz⟩ := hdec D (fun _ => n) hclass hrange p (subset_closure hp)
  obtain ⟨c, _, hval⟩ := hz r (L * normLp 1 (volume.restrict D) G) v hr
    (fun _ => hrρ) (mul_nonneg hL.le lpNorm_nonneg)
    ⟨V, hV, sdiff_subset.trans hVset, hvV⟩ hvfar
  let w : Field d m := fun x => v x - c
  have hfd (x : Point d) : fderiv ℝ w x = fderiv ℝ v x := fderiv_sub_const c
  have hf (i : Fin d) : flux (adjoint A) w i = flux (adjoint A) v i := by
    funext x
    simp only [flux, derivCoord, hfd]
  have hwg : gradVec w = gradVec v := by
    funext x
    simp only [gradVec, derivCoord, hfd]
  refine ⟨w, ⟨V, hV, hVset, hvV.sub contDiffOn_const⟩, ?_, ?_, ?_⟩
  · intro x hx
    simpa only [ellipticOp, hf, Pi.zero_apply, zero_sub] using hvop hx
  · intro x hx
    have hxout : x ∉ D := by
      intro h
      exact hx.2 (by rwa [hD.interior_eq])
    have hxG : G x = 0 := image_eq_zero_of_notMem_tsupport
      (fun ht => hxout (hrD (hGs ht)))
    have hrow (i : Fin d) : fluxRow G i x = 0 := by
      ext α
      simp [fluxRow, hxG, vec]
    simpa only [conormal, hf, normalFlux, hrow, smul_zero, Finset.sum_const_zero, Pi.zero_apply]
      using hvbc x hx
  · intro y hy hyr
    have hyr' : 4 * r ≤ dist p y := (mul_le_mul_of_nonneg_right hK hr.le).trans hyr
    constructor
    · calc
        _ ≤ P * (L * normLp 1 (volume.restrict D) G) * dist p y ^ (1 - (d : ℝ)) :=
          hval y hy hyr
        _ = (P * L) * dist p y ^ (1 - (d : ℝ)) * normLp 1 (volume.restrict D) G := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_right L (P * L)) (Real.rpow_nonneg (dist_nonneg) _)) lpNorm_nonneg
    · rw [hwg]
      calc
        _ ≤ (L * normLp 1 (volume.restrict D) G) * dist p y ^ (-(d : ℝ)) := hvfar y hy hyr'
        _ = L * dist p y ^ (-(d : ℝ)) * normLp 1 (volume.restrict D) G := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_left L (P * L)) (Real.rpow_nonneg (dist_nonneg) _)) lpNorm_nonneg

end BoundaryLayers.NeumannGradient
