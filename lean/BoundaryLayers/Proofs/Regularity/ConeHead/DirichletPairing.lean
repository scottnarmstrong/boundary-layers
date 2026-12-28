/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeHead.Reciprocity
public import BoundaryLayers.Proofs.Regularity.Points.Means
public import BoundaryLayers.Proofs.Regularity.KernelDirichlet.Factors
import all BoundaryLayers.Proofs.Regularity.KernelDirichlet.Main
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Phase.SmoothOutputsAndTangentialSymbols.FaceJet

/-! The Dirichlet kernel tested against a fixed datum. -/

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers.ConeHead

variable {d m : ℕ} {ell : ℝ} {A : Coeff d m} {H : Tensor d m}
  {χstar : Corrector d m} {n : Point d} {f : Field d m}
  {v : LiftFunction d m} {V : CylinderCorrector d m}

public theorem corrector_test_smooth (hχ : IsCorrector (adjoint A) χstar) (j : Fin d) (β : Fin m) :
    TorusSmooth (fun y => -χstar j β y) :=
  ⟨(hχ j β).1.neg, fun y z => congrArg Neg.neg ((hχ j β).2.1 y z)⟩

public theorem dirichlet_pairing (hd : 2 ≤ d) (hm : 0 < m) (hE : Elliptic ell A)
    (hA : SmoothCoefficients A) (hχ : IsCorrector (adjoint A) χstar)
    (hn : Diophantine n) (hf : TorusSmooth f) (hv : DirichletLift A n f v)
    (hV : DirichletLayers A χstar n V) (a : Fin m)
    (hcell : ∀ γ b, Continuous (KernelDirichlet.cellFactor (adjoint A) χstar γ b)) :
    average (fun y => ∑ b, dirichletMultiplier A H χstar V n y a b * f y b) =
      ∑ γ, (normalBlock H n)⁻¹ a γ *
        (average (fun y => ∑ b, KernelDirichlet.cellFactor (adjoint A) χstar γ b (n, y) * f y b) +
          ∑ l, n l * phasePair (fun y => -χstar l γ y) (traceFlux A n v)) := by
  have hadj := (CellAdjointCoefficients.proof d m ell A).2.1 hA
  let S (γ : Fin m) (y : Point d) :=
    ∑ b, KernelDirichlet.cellFactor (adjoint A) χstar γ b (n, y) * f y b
  let T (l : Fin d) (γ : Fin m) (y : Point d) :=
    inner ℝ (f y) (traceFlux (adjoint A) n (V l γ) y)
  have hS (γ : Fin m) : Continuous (S γ) :=
    continuous_finsetSum _ fun b _ => ((hcell γ b).comp
      (continuous_const.prodMk continuous_id)).mul ((PiLp.continuous_apply 2 _ b).comp hf.1.continuous)
  have hT (l : Fin d) (γ : Fin m) : Continuous (T l γ) :=
    hf.1.continuous.inner ((PhaseFaceJet.proof (adjoint A) n (V l γ) hadj
      (hV.2 l γ).1.1).1.1.continuous)
  have heq (y : Point d) :
      (∑ b, dirichletMultiplier A H χstar V n y a b * f y b) =
        ∑ γ, (normalBlock H n)⁻¹ a γ * (S γ y + ∑ l, n l * T l γ y) := by
    simp_rw [KernelDirichlet.transpose_flux_entry hχ hV]
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    simp only [S, T, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [heq]
  unfold average
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun γ _ => ?_
    rw [integral_const_mul]
    apply congrArg ((normalBlock H n)⁻¹ a γ * ·)
    let U (y : Point d) := ∑ l, n l * T l γ y
    have hU : Integrable U (torus d) := PointExpansion.phase_integrable
      (continuous_finsetSum _ fun l _ => continuous_const.mul (hT l γ))
    have hi : (∫ y, S γ y + U y ∂torus d) = (∫ y, S γ y ∂torus d) + ∫ y, U y ∂torus d :=
      integral_add (PointExpansion.phase_integrable (hS γ)) hU
    change (∫ y, S γ y + U y ∂torus d) = (∫ y, S γ y ∂torus d) + _
    rw [hi]
    apply congrArg ((∫ y, S γ y ∂torus d) + ·)
    have hUsum : (∫ y, U y ∂torus d) = ∑ l, ∫ y, n l * T l γ y ∂torus d :=
      integral_finsetSum Finset.univ fun l _ =>
        PointExpansion.phase_integrable (continuous_const.mul (hT l γ))
    rw [hUsum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ·
      rw [integral_const_mul]
      have hr := phase_reciprocity hd hm hE hA hn
        (g := .inl f) (g' := .inl (fun y => -χstar l γ y))
        (v := v) (w := V l γ) ⟨hf, hv⟩ ⟨corrector_test_smooth hχ l γ, (hV.2 l γ).1⟩
      have htrace : (fun y => V l γ (y, 0)) = fun y => -χstar l γ y :=
        funext (hV.2 l γ).1.2.2
      rw [htrace, funext hv.2.2] at hr
      apply congrArg (n l * ·)
      change phasePair f (traceFlux (adjoint A) n (V l γ)) = _
      rw [← hr]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => real_inner_comm _ _)
  · exact fun γ _ => PointExpansion.phase_integrable
      (continuous_const.mul ((hS γ).add (continuous_finsetSum _ fun l _ => continuous_const.mul (hT l γ))))

end BoundaryLayers.ConeHead
