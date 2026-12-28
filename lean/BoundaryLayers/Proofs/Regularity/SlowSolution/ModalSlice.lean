/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Cones
import all BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import BoundaryLayers.Proofs.Regularity.SlowSolution.Decay
import all BoundaryLayers.Proofs.Regularity.Symbol.Exact
import BoundaryLayers.Proofs.Lift.TailEnergy.TailAux
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Differentiating the Fourier coefficients of an arbitrary slow slice. -/

open Set ContinuousLinearMap
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {d : ℕ} {ι : Type} [Fintype ι]

private def componentCLM (a : ι) : Vec ι →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj a)

public theorem phaseSlice_depth_deriv {f : Point d × ℝ → Vec ι}
    (hf : SmoothNear (cylinder d) f) (k : PhaseMode d) {t : ℝ} (ht : 0 ≤ t) (a : ι) :
    HasDerivAt (fun s : ℝ => phaseSlice (fun y => f (y, s)) k a)
      (phaseSlice (fun y => fderiv ℝ f (y, t) (0, 1)) k a) t := by
  have hfc : SmoothNear (cylinder d) (componentCLM a ∘ f) := by
    obtain ⟨U, hU, hs, hF⟩ := hf
    exact ⟨U, hU, hs, (componentCLM a).contDiff.comp_contDiffOn hF⟩
  have h := movingScalarDeriv 0 hfc k ht
  have heq (y : Point d) : fderiv ℝ (componentCLM a ∘ f) (y, t) (0, 1) =
      componentCLM a (fderiv ℝ f (y, t) (0, 1)) := by
    obtain ⟨U, hU, hsub, hF⟩ := hf
    have hd := (hF.contDiffAt (hU.mem_nhds (hsub (show (y, t) ∈ cylinder d from ht)))).differentiableAt
      (by simp)
    rw [((componentCLM a).hasFDerivAt.comp (y, t) hd.hasFDerivAt).fderiv, comp_apply]
  change HasDerivAt (fun s => movingScalar 0 (⇑(componentCLM a) ∘ f) k s) _ t at h
  simp only [movingScalar, smul_zero, add_zero, heq] at h
  exact h

public theorem phaseSlice_theta_deriv {f : Point d × ℝ → Vec ι}
    (hf : SmoothNear (cylinder d) f)
    (k : PhaseMode d)
    {t : ℝ} (ht : 0 ≤ t) (hp : Periodic (fun y => f (y, t))) (a : ι) (v : Point d) :
    phaseSlice (fun y => fderiv ℝ f (y, t) (v, 0)) k a =
      cellSymbol k v * phaseSlice (fun y => f (y, t)) k a := by
  have hf' (y : Point d) : ContDiffAt ℝ ∞ f (y, t) := by
    obtain ⟨U, hU, hsub, hF⟩ := hf
    exact hF.contDiffAt (hU.mem_nhds (hsub ht))
  have hs : TorusSmooth (fun y => componentCLM a (f (y, t))) := by
    refine ⟨contDiff_iff_contDiffAt.mpr fun y => ?_, fun y z => congrArg (componentCLM a) (hp y z)⟩
    exact (componentCLM a).contDiff.comp_contDiffAt y
      ((hf' y).comp y (contDiffAt_id.prodMk contDiffAt_const))
  have h := TorusFourierDerivative.proof d _ hs v k
  have heq (y : Point d) : fderiv ℝ (fun y => componentCLM a (f (y, t))) y v =
      componentCLM a (fderiv ℝ f (y, t) (v, 0)) := by
    let L : Point d →L[ℝ] Point d × ℝ :=
      (ContinuousLinearMap.id ℝ (Point d)).prod (0 : Point d →L[ℝ] ℝ)
    have hL : HasFDerivAt (fun y : Point d => (y, t)) L y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
    have hd := ((componentCLM a).hasFDerivAt.comp (y, t)
      ((hf' y).differentiableAt (by simp)).hasFDerivAt).comp y hL
    exact congrArg (fun D : Point d →L[ℝ] ℂ => D v) hd.fderiv
  simp_rw [heq] at h
  exact h

public theorem phaseSlice_hasDerivAt {f : Point d × ℝ → Vec ι}
    (hf : SmoothNear (cylinder d) f) (k : PhaseMode d) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ => phaseSlice (fun y => f (y, s)) k)
      (phaseSlice (fun y => fderiv ℝ f (y, t) (0, 1)) k) t := by
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℂ)).symm.toContinuousLinearMap
  have h : HasDerivAt (fun s a => phaseSlice (fun y => f (y, s)) k a)
      (fun a => phaseSlice (fun y => fderiv ℝ f (y, t) (0, 1)) k a) t :=
    hasDerivAt_pi.mpr fun a => phaseSlice_depth_deriv hf k ht a
  exact E.hasFDerivAt.comp_hasDerivAt t h

public theorem coeff_real_linear {I : Type*} [Fintype I] (b : I → ℝ) (f : I → Point d → ℝ)
    (hf : ∀ i, TorusSmooth (f i)) (k : PhaseMode d) :
    cellCoeff (fun x => ((∑ i, b i * f i x : ℝ) : ℂ)) k =
      ∑ i, (b i : ℂ) * cellCoeff (fun x => (f i x : ℂ)) k := by
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  rw [RegShifted.coeff_sum]
  · apply Finset.sum_congr rfl
    intro i _
    unfold cellCoeff average
    simp_rw [mul_left_comm (cellCharacter (-k) _)]
    exact MeasureTheory.integral_const_mul _ _
  · intro i
    exact ⟨contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hf i).1),
      fun x z => congrArg (fun a : ℝ => (b i : ℂ) * (a : ℂ)) ((hf i).2 x z)⟩

public theorem phaseSlice_phaseFlux {m : ℕ} (H : Tensor d m)
    {D : Point d → Vec (Fin d × Fin m)} (hD : TorusSmooth D) (k : PhaseMode d) :
    phaseSlice (fun x => vec fun a : Fin d × Fin m => ∑ i, ∑ β, H a.1 i a.2 β * D x (i, β)) k =
      tensorMap H (phaseSlice D k) := by
  ext ⟨i, α⟩
  let f (a : Fin d × Fin m) (x : Point d) := D x a
  let b (a : Fin d × Fin m) := H i a.1 α a.2
  have hf (a : Fin d × Fin m) : TorusSmooth (f a) :=
    ⟨(EuclideanSpace.proj a : Vec (Fin d × Fin m) →L[ℝ] ℝ).contDiff.comp hD.1,
      fun x z => congrArg (fun y : Vec (Fin d × Fin m) => y a) (hD.2 x z)⟩
  have hh := coeff_real_linear b f hf k
  change cellCoeff (fun x => ((∑ j, ∑ β, H i j α β * D x (j, β) : ℝ) : ℂ)) k =
    ∑ j, ∑ β, (H i j α β : ℂ) * cellCoeff (fun x => (D x (j, β) : ℂ)) k
  simpa only [Fintype.sum_prod_type, b, f] using hh

public theorem phaseSlice_normal {m : ℕ} (n : Point d)
    {Q : Point d → Vec (Fin d × Fin m)} (hQ : TorusSmooth Q) (k : PhaseMode d) :
    phaseSlice (fun x => vec fun α : Fin m => ∑ i, n i * Q x (i, α)) k =
      phaseContract n (phaseSlice Q k) := by
  ext α
  let f (i : Fin d) (x : Point d) := Q x (i, α)
  have hf (i : Fin d) : TorusSmooth (f i) :=
    ⟨(EuclideanSpace.proj (i, α) : Vec (Fin d × Fin m) →L[ℝ] ℝ).contDiff.comp hQ.1,
      fun x z => congrArg (fun y : Vec (Fin d × Fin m) => y (i, α)) (hQ.2 x z)⟩
  exact coeff_real_linear (fun i : Fin d => n i) f hf k

end BoundaryLayers.SlowSolutionProof
