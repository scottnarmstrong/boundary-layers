/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Bdry.Comparison

/-! The planar derivative and its affine contribution, SZ16 L2252–2266 and L2302–2331. -/

noncomputable section

open Set
open scoped ContDiff

namespace BoundaryLayers

/-- Along a tangent line the depth is zero and the amplitude cancels the phase scale. -/
public theorem BdryFlatNeumannFactor.proof : BdryFlatNeumannFactor.Stmt := by
  intro d m A χ H V n a ε hχ hV hε x hx θ W i j k β
  let T := tangent n i j
  have hT : inner ℝ T n = 0 := by
    simp [T, tangent, inner_sub_left, real_inner_smul_left, basis,
      EuclideanSpace.inner_single_left, mul_comm (n i) (n j)]
  have hθ : inner ℝ θ n = ε⁻¹ * a := by
    simp [θ, real_inner_smul_left, hx]
  let t : Point d → ℝ := fun y => ε⁻¹ * a - inner ℝ y n
  let L : Point d → Point d × ℝ := fun y => (y + t y • n, t y)
  have hL : ContDiff ℝ ∞ L := by
    have ht : ContDiff ℝ ∞ t := contDiff_const.sub (contDiff_id.inner ℝ contDiff_const)
    exact (contDiff_id.add (ht.smul contDiff_const)).prodMk ht
  have hLθ : L θ = (θ, 0) := by simp [L, t, hθ]
  obtain ⟨U, hU, hsub, hVU⟩ := (hV.2 k β).1.1.1
  have hVd : DifferentiableAt ℝ (V k β) (θ, 0) :=
    (hVU.contDiffAt (hU.mem_nhds (hsub (by simp [cylinder])))).differentiableAt (by simp)
  let F : Field d m := fun y => affine k β y + χ k β y + V k β (L y)
  let G : Field d m := fun y => affine k β y + χ k β y + V k β (y, 0)
  let P : Point d →L[ℝ] Value m := (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (basis β)
  have hp : DifferentiableAt ℝ (affine k β) θ := P.differentiableAt
  have hc := (hχ k β).1.differentiable (by simp) θ
  have hFd : DifferentiableAt ℝ F θ :=
    (hp.add hc).add ((hLθ.symm ▸ hVd).comp θ (hL.differentiable (by simp) θ))
  have hGd : DifferentiableAt ℝ G θ :=
    (hp.add hc).add (hVd.comp θ (differentiableAt_id.prodMk (differentiableAt_const _)))
  have hW : W k β = fun y => ε • F (ε⁻¹ • y) := by
    funext y
    have hP : ε • affine k β (ε⁻¹ • y) = affine k β y := by
      change ε • P (ε⁻¹ • y) = P y
      rw [map_smul, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
    simp only [F, smul_add, hP, W, affineCell]
    simp only [L, t, liftLeaf, add_zero]
  have hscale : fderiv ℝ (W k β) x T = fderiv ℝ F θ T := by
    let S : Point d →L[ℝ] Point d := ε⁻¹ • ContinuousLinearMap.id ℝ _
    have hd := (hFd.hasFDerivAt.comp x S.hasFDerivAt).const_smul ε
    rw [hW, show fderiv ℝ (fun y => ε • F (ε⁻¹ • y)) x = _ from hd.fderiv]
    change ε • (fderiv ℝ F θ) (ε⁻¹ • T) = _
    rw [map_smul, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  have hline : (fun s : ℝ => F (θ + s • T)) = fun s => G (θ + s • T) := by
    funext s
    have ht : t (θ + s • T) = 0 := by
      simp [t, inner_add_left, real_inner_smul_left, hθ, hT]
    simp [F, G, L, ht]
  have hlineD : HasDerivAt (fun s : ℝ => θ + s • T) T 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const T).const_add θ
  have hline₀ : θ + (0 : ℝ) • T = θ := by simp
  have hf : HasDerivAt (fun s => F (θ + s • T)) (fderiv ℝ F θ T) (0 : ℝ) := by
    have hF₀ : HasFDerivAt F (fderiv ℝ F θ) (θ + (0 : ℝ) • T) := by
      rw [hline₀]
      exact hFd.hasFDerivAt
    exact hF₀.comp_hasDerivAt 0 hlineD
  have hg : HasDerivAt (fun s => G (θ + s • T)) (fderiv ℝ G θ T) (0 : ℝ) := by
    have hG₀ : HasFDerivAt G (fderiv ℝ G θ) (θ + (0 : ℝ) • T) := by
      rw [hline₀]
      exact hGd.hasFDerivAt
    exact hG₀.comp_hasDerivAt 0 hlineD
  exact hscale.trans (by rw [← hf.deriv, hline, hg.deriv])

end BoundaryLayers
