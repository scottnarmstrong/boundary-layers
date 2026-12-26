/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Data.Formula
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Integrability of the phase averages in AKMP L1598–1607 and
SZ16 L2313–2331. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace BoundaryLayers

variable {d m : ℕ}

private theorem continuous_integrable_torus {f : Point d → Value m} (hf : Continuous f) :
    Integrable f (torus d) := by
  let K : Set (Fin d → ℝ) := univ.pi fun _ => Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hcompact := hK.image (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d => ℝ))
  exact (hf.continuousOn.integrableOn_compact hcompact).mono_set
    (fun x hx => ⟨fun i => x i, fun i _ => ⟨(hx i).1, (hx i).2.le⟩, rfl⟩)

private theorem continuous_vec {ι : Type} [Fintype ι] {f : Point d → ι → ℝ}
    (hf : ∀ i, Continuous fun θ => f θ i) : Continuous fun θ => vec (f θ) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi hf)

private theorem depth_deriv_continuous {v : LiftFunction d m}
    (hv : SmoothNear (cylinder d) v) :
    Continuous (fun θ : Point d => fderiv ℝ v (θ, 0) (0, 1)) := by
  obtain ⟨U, hU, hsub, hv⟩ := hv
  have hdepth : ∀ θ : Point d, (θ, (0 : ℝ)) ∈ U :=
    fun θ => hsub (show (θ, (0 : ℝ)) ∈ cylinder d by simp [cylinder])
  have hcomp : Continuous (fun θ : Point d => fderiv ℝ v (θ, 0)) :=
    continuousOn_univ.mp
      ((hv.continuousOn_fderiv_of_isOpen hU (by simp)).comp
        (continuous_id.prodMk continuous_const).continuousOn (fun θ _ => hdepth θ))
  exact hcomp.clm_apply continuous_const

private theorem dirichlet_continuous {A : Coeff d m} {χ : Corrector d m}
    {V : CylinderCorrector d m} {n : Point d} {g : Field d m}
    (H : Tensor d m) (hA : SmoothCoefficients A) (hχ : IsCorrector (adjoint A) χ)
    (hV : DirichletLayers A χ n V) (hg : Continuous g) :
    Continuous (dirichletIntegrand A H χ V n g) := by
  have hslope (α β : Fin m) : Continuous (fun θ => normalSlope χ V n θ α β) := by
    simp only [normalSlope, Matrix.add_apply, Matrix.of_apply]
    apply continuous_const.add
    refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
    have hχk := ((hχ k β).1.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := n))
    have hVk := depth_deriv_continuous (hV.2 k β).1.1.1
    exact ((PiLp.continuous_apply 2 _ α).comp hχk).sub
      ((PiLp.continuous_apply 2 _ α).comp hVk)
  have hnormal (α β : Fin m) : Continuous (fun θ => normalBlock (A θ) n α β) := by
    simp only [normalBlock, Matrix.of_apply]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (hA.2 i j α β).continuous).mul continuous_const
  unfold dirichletIntegrand
  refine continuous_vec fun α => ?_
  simp only [Matrix.mulVec_apply_eq_sum, dirichletMultiplier, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact continuous_finsetSum _ fun β _ =>
    (continuous_finsetSum _ fun i _ =>
      (continuous_finsetSum _ fun j _ => continuous_const.mul (hslope i j)).mul (hnormal i β)).mul
        ((PiLp.continuous_apply 2 _ β).comp hg)

private theorem neumann_continuous {A : Coeff d m} {H : Tensor d m} {χ : Corrector d m}
    {V : CylinderCorrector d m} {n : Point d} {g : Point d → Vec (NeumannIndex d m)}
    (hχ : IsCorrector (adjoint A) χ) (hV : NeumannLayers A H χ n V) (hg : Continuous g)
    (k : Fin d) : Continuous (neumannMeanIntegrand χ V n g k) := by
  have hd (β : Fin m) : ContDiff ℝ ∞
      (fun θ => affine k β θ + χ k β θ + V k β (θ, 0)) := by
    obtain ⟨U, _, hsub, hV⟩ := (hV.2 k β).1.1.1
    have ha : ContDiff ℝ ∞ (affine k β) :=
      ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin d => ℝ) k).smulRight (basis β)).contDiff
    have ht : ContDiff ℝ ∞ (fun θ : Point d => V k β (θ, 0)) :=
      hV.comp_contDiff (contDiff_id.prodMk contDiff_const)
        (fun θ => hsub (show (θ, (0 : ℝ)) ∈ cylinder d by simp [cylinder]))
    exact (ha.add (hχ k β).1).add ht
  unfold neumannMeanIntegrand
  refine continuous_vec fun β => continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun α _ => ?_
  exact ((PiLp.continuous_apply 2 _ (i, j, α)).comp hg).mul
    ((PiLp.continuous_apply 2 _ α).comp
      (((hd β).continuous_fderiv (by simp)).clm_apply continuous_const))

/-- The continuous phase integrands are integrable on the half-open cell by
restriction from the compact closed cube. -/
public theorem DataFiberIntegrable.proof : DataFiberIntegrable.Stmt := by
  intro d m A H χ hA hχ n V
  constructor
  · intro hV g hg
    exact continuous_integrable_torus (dirichlet_continuous H hA hχ hV hg)
  · intro hV g hg k
    exact continuous_integrable_torus (neumann_continuous hχ hV hg k)

end BoundaryLayers
