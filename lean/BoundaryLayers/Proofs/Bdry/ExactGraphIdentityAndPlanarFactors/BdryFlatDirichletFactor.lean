/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Comparison
public import BoundaryLayers.Statements.Lift.Physical
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns

/-! Planar adjoint flux from the inward profile, SZ17 L642–672 and AKMP L1598–1605.
The microscopic normal block multiplies the slope on the left before transposition. -/

noncomputable section

open Set
open scoped ContDiff

namespace BoundaryLayers

variable {d m : ℕ}

private theorem correctedPlanarDerivative (hLeaf : LiftLeafCalculus.Stmt)
    {A : Coeff d m} (hA : SmoothCoefficients A)
    {χ : Corrector d m} (hχ : IsCorrector (adjoint A) χ)
    {V : CylinderCorrector d m} {n : Point d} (hV : DirichletLayers A χ n V)
    {a ε : ℝ} (hε : 0 < ε) {x : Point d} (hx : inner ℝ x n = a)
    (j k : Fin d) (β : Fin m) :
    let θ := ε⁻¹ • x
    let W := fun y =>
      affineCell χ ε k β y + ε • liftLeaf n (ε⁻¹ * a) 0 (V k β) (ε⁻¹ • y)
    derivCoord j W x =
      basis j k • basis β + n j •
        (fderiv ℝ (χ k β) θ n - fderiv ℝ (V k β) (θ, 0) (0, 1)) := by
  intro θ W
  let v := V k β
  let u := liftLeaf n (ε⁻¹ * a) 0 v
  let P : Point d →L[ℝ] Value m := (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (basis β)
  let S : Point d →L[ℝ] Point d := ε⁻¹ • ContinuousLinearMap.id ℝ _
  have hθ : inner ℝ θ n = ε⁻¹ * a := by simp [θ, real_inner_smul_left, hx]
  have hA' := (CellAdjointCoefficients.proof d m 1 A).2.1 hA
  have hv := (hV.2 k β).1
  obtain ⟨hu, hder, _⟩ := hLeaf d m (adjoint A) hA' n 0 (ε⁻¹ * a) hV.1 v hv.1.1
  obtain ⟨U, hU, huU, hUdiff⟩ := hu
  have hud : DifferentiableAt ℝ u θ :=
    (hUdiff.contDiffAt (hU.mem_nhds (huU hθ.le))).differentiableAt (by simp)
  have hχd := (hχ k β).1.differentiable (by simp) θ
  have hW := (P.hasFDerivAt.add
    ((hχd.hasFDerivAt.comp x S.hasFDerivAt).const_smul ε)).add
    ((hud.hasFDerivAt.comp x S.hasFDerivAt).const_smul ε)
  have hWder : derivCoord j W x =
      basis j k • basis β + fderiv ℝ (χ k β) θ (basis j) + derivCoord j u θ := by
    unfold derivCoord
    rw [show fderiv ℝ W x = _ from hW.fderiv]
    change basis j k • basis β + ε • fderiv ℝ (χ k β) θ (ε⁻¹ • basis j) +
      ε • fderiv ℝ u θ (ε⁻¹ • basis j) = _
    simp only [map_smul, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  have huj : derivCoord j u θ = liftDeriv n j v (θ, 0) := by
    simpa only [hθ, sub_self, zero_smul, add_zero] using hder j θ hθ.le
  let C := fderiv ℝ (χ k β) θ
  let D := fderiv ℝ v (θ, 0)
  obtain ⟨O, hO, hvO, hOd⟩ := hv.1.1
  have hvd : DifferentiableAt ℝ v (θ, 0) :=
    (hOd.contDiffAt (hO.mem_nhds (hvO (by simp [cylinder])))).differentiableAt (by simp)
  have htrace : ∀ w : Point d, D (w, 0) = -C w := by
    intro w
    have heq : (fun y => v (y, 0)) = fun y => -χ k β y := funext hv.2.2
    have hi : HasFDerivAt (fun y : Point d => (y, (0 : ℝ)))
        ((ContinuousLinearMap.id ℝ (Point d)).prod 0) θ :=
      (hasFDerivAt_id θ).prodMk (hasFDerivAt_const (0 : ℝ) θ)
    have hd := (hvd.hasFDerivAt.comp θ hi).fderiv
    change fderiv ℝ (fun y => v (y, 0)) θ = _ at hd
    have hc := hχd.hasFDerivAt.neg
    rw [heq, show fderiv ℝ (fun y => -χ k β y) θ = _ from hc.fderiv] at hd
    exact congrArg (fun L : Point d →L[ℝ] Value m => L w) hd.symm
  rw [hWder, huj, liftDeriv]
  change basis j k • basis β + C (basis j) + D (project n (basis j), -n j) = _
  have hj : inner ℝ n (basis j) = n j := by
    rw [real_inner_comm]
    simp [basis, EuclideanSpace.inner_single_left]
  rw [show (project n (basis j), -n j) =
      (basis j, 0) - n j • (n, 0) - n j • (0, 1) by simp [project, hj],
    map_sub, map_sub, map_smul, map_smul, htrace, htrace, smul_neg, smul_sub]
  abel

/-- Contract the derivative of the normal affine combination with the adjoint tensor.
The slope is its input column, so the adjoint normal block is the left matrix factor. -/
public theorem BdryFlatDirichletFactor.of_inputs (hLeaf : LiftLeafCalculus.Stmt) :
    BdryFlatDirichletFactor.Stmt := by
  intro d m A χ V n a ε hA hχ hV hε x hx θ W β
  classical
  let u := fun k γ => fderiv ℝ (χ k β) θ n γ -
      fderiv ℝ (V k β) (θ, 0) (0, 1) γ
  have hsum (j : Fin d) (γ : Fin m) :
      (∑ k, n k * derivCoord j (W k β) x γ) = n j * normalSlope χ V n θ γ β := by
    have hd (k : Fin d) := correctedPlanarDerivative hLeaf hA hχ hV hε hx j k β
    simp only [W, hd, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    simp only [normalSlope, Matrix.add_apply, Matrix.of_apply]
    change (∑ k, n k * (basis j k * basis β γ + n j * u k γ)) = _
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hfirst : (∑ k, n k * (basis j k * basis β γ)) = n j * basis β γ := by
      simp [basis, PiLp.single_apply, mul_ite]
    have hsecond : (∑ k, n k * (n j * u k γ)) = n j * ∑ k, n k * u k γ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hb : basis β γ = (1 : Block m) γ β := by
      simp [basis, PiLp.single_apply, Matrix.one_apply, eq_comm]
    rw [hfirst, hsecond, hb]
  ext α
  simp only [bdryNormalFactor, conormal, flux, oscillating, normalBlock, Matrix.mul_apply,
    Matrix.of_apply, vec, PiLp.toLp_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  calc
    _ = ∑ γ, ∑ i, ∑ j, (n i * adjoint A θ i j α γ) *
          (∑ k, n k * derivCoord j (W k β) x γ) := by
      simp only [Finset.mul_sum]
      conv_rhs =>
        rw [Finset.sum_comm]
        enter [2, i]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by
      simp only [hsum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun γ _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end BoundaryLayers
