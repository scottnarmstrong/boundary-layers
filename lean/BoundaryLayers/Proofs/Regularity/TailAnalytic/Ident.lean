/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeSum.Current
import all BoundaryLayers.Proofs.Regularity.ConeSum.Dirichlet
import BoundaryLayers.Proofs.Regularity.SlowSolution.Modes

/-! Identification of the real finite-mode limits. -/

open Filter
open scoped Topology

noncomputable section

namespace BoundaryLayers.TailAnalytic

variable {d D m : ℕ}

private theorem plane_support {ι : Type} [Fintype ι] {k j : PhaseMode d}
    (hk : PrimitiveVector k) {J : Point d → Vec ι} (hJ : PlaneFunction (direction k) J)
    (hj : ¬ ∃ c : ℤ, j = c • k) :
    phaseSlice J j = 0 := by
  apply PiLp.ext
  intro b
  change cellCoeff (fun θ => (J θ b : ℂ)) j = 0
  have hPb : PlaneFunction (direction k) (fun θ => (J θ b : ℂ)) := by
    refine ⟨⟨Complex.ofRealCLM.contDiff.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.comp hJ.1.1),
      fun θ z => congrArg (fun v : Vec ι => (v b : ℂ)) (hJ.1.2 θ z)⟩,
      fun θ θ' h => congrArg (fun v : Vec ι => (v b : ℂ)) (hJ.2 θ θ' h)⟩
  exact SlowSolutionProof.scalar_plane_support hk hPb fun c h => hj ⟨c, h⟩

public theorem exact_tail_limit (h : RegRationalLimit.Stmt) (hD : 1 ≤ D)
    {A : Coeff (D + 1) m} {ell : ℝ} (hA : SmoothCoefficients A) (he : Elliptic ell A)
    {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
    (hL : PhaseKernelRep A 1 0 L) {k : PhaseMode (D + 1)} (hk : PrimitiveVector k)
    {f φ : Field (D + 1) m} (hf : TorusSmooth f) (hφ : LayerLimit A (direction k) f φ)
    {x : PhaseSeq (D + 1) (PhaseVec (Fin m))} (hx : ∀ j, x j = phaseSlice f j)
    (j : PhaseMode (D + 1)) :
    Tendsto (fun R => ballTail L R (direction k) x j) atTop (𝓝 (phaseSlice φ j)) :=
  (tail_limit hA he hL hk hD h hf hφ hx).1 j

open scoped Classical in
public theorem exact_current_limit (h : RegRationalLimit.Stmt) (hD : 1 ≤ D)
    {A : Coeff (D + 1) m} {ell : ℝ} (hA : SmoothCoefficients A) (he : Elliptic ell A)
    {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
    (hL : PhaseKernelRep A 1 0 L) {k : PhaseMode (D + 1)} (hk : PrimitiveVector k)
    {w : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m} (hw : ∀ i j, TorusSmooth (w i j))
    {J : Point (D + 1) → Vec (Fin (D + 1) × Fin m)} (hJ : LayerCurrent A (direction k) w J)
    {x : PhaseSeq (D + 1) (PhaseGrad (D + 1) m)} (hx : ∀ j, x j = tangentArray (direction k) w j)
    (j : PhaseMode (D + 1)) :
    Tendsto (fun R => if ∃ c : ℤ, j = c • k then ballCurrent L R (direction k) x j else 0)
      atTop (𝓝 (phaseSlice J j)) := by
  by_cases hj : ∃ c : ℤ, j = c • k
  · obtain ⟨c, rfl⟩ := hj
    simpa only [ite_eq_left (show ∃ c' : ℤ, c • k = c' • k from ⟨c, rfl⟩)] using
      (ConeSum.currentLimit h hD hA he hL hk hw hJ hx).1 c
  · simp only [ite_eq_right hj, plane_support hk hJ.1 hj]
    exact tendsto_const_nhds

end BoundaryLayers.TailAnalytic
