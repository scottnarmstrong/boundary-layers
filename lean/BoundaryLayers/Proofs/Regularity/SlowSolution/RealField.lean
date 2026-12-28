/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowSolution.Equation

/-! Return to real-valued potentials and fluxes. -/

open ContinuousLinearMap
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {d m : ℕ} {ι : Type} [Fintype ι]

@[expose] public def realVector (a : PhaseVec ι) : Vec ι :=
  vec fun i => (a i).re

public theorem norm_realVector_le (a : PhaseVec ι) : ‖realVector a‖ ≤ ‖a‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg a)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  rw [show ‖realVector a i‖ = |(a i).re| by rfl]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _

public theorem realVector_smooth {f : Point d → PhaseVec ι} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => realVector (f x)) := by
  apply (contDiff_piLp 2).mpr
  intro i
  let L : PhaseVec ι →L[ℝ] ℝ := Complex.reCLM.comp ((EuclideanSpace.proj i).restrictScalars ℝ)
  exact L.contDiff.comp hf

private theorem fderiv_re_component {f : Point d → PhaseVec ι}
    {x : Point d} (hf : DifferentiableAt ℝ f x) (v : Point d) (i : ι) :
    fderiv ℝ (fun y => (f y i).re) x v = (fderiv ℝ f x v i).re := by
  let L := Complex.reCLM.comp ((EuclideanSpace.proj i).restrictScalars ℝ)
  exact congrArg (fun D : Point d →L[ℝ] ℝ => D v)
    (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

private theorem coord_real_fderiv {f : Point d → PhaseVec ι}
    {x : Point d} (hf : DifferentiableAt ℝ f x) (v : Point d) (i : ι) :
    fderiv ℝ (fun y => realVector (f y)) x v i = (fderiv ℝ f x v i).re := by
  have hR : DifferentiableAt ℝ (fun y => realVector (f y)) x := by
    apply (differentiableAt_piLp 2).mpr
    intro j
    exact (Complex.reCLM.comp ((EuclideanSpace.proj j).restrictScalars ℝ)).differentiableAt.comp x hf
  have hd := ((EuclideanSpace.proj i).hasFDerivAt.comp x hR.hasFDerivAt).fderiv
  rw [← fderiv_re_component hf v i]
  exact (congrArg (fun D : Point d →L[ℝ] ℝ => D v) hd).symm

public theorem flux_realVector (H : Tensor d m) {f : Point d → PhaseVec (Fin m)}
    {x : Point d} (hf : DifferentiableAt ℝ f x) (i : Fin d) (α : Fin m) :
    flux (fun _ => H) (fun y => realVector (f y)) i x α =
      ((tensorMap H) (complexGradient f x) (i, α)).re := by
  change (∑ j, ∑ β, H i j α β * fderiv ℝ (fun y => realVector (f y)) x (basis j) β) =
    (∑ j, ∑ β, (H i j α β : ℂ) * (fderiv ℝ f x (basis j)) β).re
  simp only [coord_real_fderiv hf, Complex.re_sum, Complex.re_ofReal_mul]

public theorem conormal_realVector (H : Tensor d m) (n : Point d)
    {f : Point d → PhaseVec (Fin m)} {x : Point d} (hf : DifferentiableAt ℝ f x) :
    conormal (fun _ => H) n (fun y => realVector (f y)) x =
      realVector (phaseContract n ((tensorMap H) (complexGradient f x))) := by
  ext α
  change ((∑ i, n i • flux (fun _ => H) (fun y => realVector (f y)) i x) : Value m) α =
    (∑ i, (n i : ℂ) * tensorMap H (complexGradient f x) (i, α)).re
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    flux_realVector H hf, Complex.re_sum, Complex.re_ofReal_mul]

public theorem equation_realVector (H : Tensor d m) {f : Point d → PhaseVec (Fin m)}
    (hf : ContDiff ℝ ∞ f) (x : Point d)
    (h : complexDivergence (fun y => tensorMap H (complexGradient f y)) x = 0) :
    ellipticOp (fun _ => H) (fun y => realVector (f y)) x = 0 := by
  let Q := fun y => tensorMap H (complexGradient f y)
  have hQ : ContDiff ℝ ∞ Q := by
    apply ((tensorMap H).restrictScalars ℝ).contDiff.comp
    apply (contDiff_piLp 2).mpr
    intro a
    have hd : ContDiff ℝ ∞ (fun y => fderiv ℝ f y (basis a.1)) :=
      (hf.fderiv_right (by simp)).clm_apply contDiff_const
    exact ((EuclideanSpace.proj a.2).restrictScalars ℝ).contDiff.comp hd
  have hrow (i : Fin d) : flux (fun _ => H) (fun y => realVector (f y)) i =
      fun y => realVector (WithLp.toLp 2 fun α => Q y (i, α)) := by
    funext y
    ext α
    exact flux_realVector H (hf.differentiable (by simp) y) i α
  have hcoord (i : Fin d) (α : Fin m) :
      derivCoord i (flux (fun _ => H) (fun y => realVector (f y)) i) x α =
        (fderiv ℝ (fun y => Q y (i, α)) x (basis i)).re := by
    rw [hrow]
    let R : Point d → PhaseVec (Fin m) := fun y => WithLp.toLp 2 (fun β => Q y (i, β))
    have hR : DifferentiableAt ℝ R x := by
      apply (differentiableAt_piLp 2).mpr
      intro β
      exact ((EuclideanSpace.proj (i, β)).restrictScalars ℝ).differentiableAt.comp x
        (hQ.differentiable (by simp) x)
    change fderiv ℝ (fun y => realVector (R y)) x (basis i) α = _
    rw [coord_real_fderiv hR]
    have hd := (((EuclideanSpace.proj α).restrictScalars ℝ).hasFDerivAt.comp x hR.hasFDerivAt).fderiv
    exact congrArg (fun D : Point d →L[ℝ] ℂ => (D (basis i)).re) hd.symm
  ext α
  have hz := congrArg (fun v : PhaseVec (Fin m) => (v α).re) h
  simp only [complexDivergence, PiLp.toLp_apply, Complex.re_sum, PiLp.zero_apply, Complex.zero_re] at hz
  simp only [ellipticOp, PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply, hcoord, Q, hz, neg_zero, PiLp.zero_apply]

end BoundaryLayers.SlowSolutionProof
