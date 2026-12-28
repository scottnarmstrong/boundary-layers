/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Symbol.Main
import all BoundaryLayers.Proofs.Regularity.Symbol.Main
import all BoundaryLayers.Proofs.Phase.AccretiveWeightedOperator.WeightedOperator
import BoundaryLayers.Proofs.Regularity.BallLimit.Layer
import BoundaryLayers.Proofs.Regularity.Ball.Output

/-! The constant-coefficient mode evolution. -/

open ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {d m : ℕ}

public theorem tensorMap_accretive {ell : ℝ} {H : Tensor d m} (hH : Elliptic ell (fun _ => H)) :
    PhaseAccretive ell ‖tensorMap H‖ (tensorMap H) := by
  refine ⟨le_rfl, fun u => ?_⟩
  have h := complex_elliptic (fun _ => H) hH 0 (fun a => u a)
  rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
  change ell * (∑ a, ‖u a‖ ^ 2) ≤
    (∑ a : Fin d × Fin m, (∑ i, ∑ β, (H a.1 i a.2 β : ℂ) * u (i, β)) *
      (starRingEnd ℂ) (u a)).re
  simpa only [Fintype.sum_prod_type, mul_comm ((starRingEnd ℂ) (u _))] using h

public theorem oneMode_dissipative {ell M : ℝ} {T : PhaseGrad d m →L[ℂ] PhaseGrad d m}
    (hell : 0 < ell) (hT : PhaseAccretive ell M T) {n ξ : Point d}
    (hn : ‖n‖ = 1) (hξ : ‖ξ‖ = 1) (hnξ : inner ℝ n ξ = 0) :
    ∃ K : ℝ, 2 ≤ K ∧ GraphDissipative K⁻¹ K (oneMode T n ξ).generator := by
  obtain ⟨j, hj, hd⟩ := RegLayerDissipative.proof
  let K : ℝ := 2 + |M| + ell⁻¹
  have hi : 0 < ell⁻¹ := inv_pos.mpr hell
  have hK : 2 ≤ K := by dsimp [K]; linarith [abs_nonneg M]
  have hM : M ≤ K := by dsimp [K]; linarith [le_abs_self M]
  have hl : ell⁻¹ ≤ K := by dsimp [K]; linarith [abs_nonneg M]
  have hKj : 2 ≤ K ^ j := hK.trans (le_self_pow₀ (by linarith) (by omega))
  obtain ⟨h1, h2⟩ := RegSymbolProof.isLayer T n ξ hell hT hn hξ hnξ hK hM hl
  exact ⟨K ^ j, hKj, hd _ _ _ _ K hK h1 h2⟩

public theorem generator_of_normal_flux {K : ℝ} {T : PhaseGrad d m →L[ℂ] PhaseGrad d m}
    {n ξ : Point d} (hK : 0 < K) (hl : (oneMode T n ξ).IsLayer K)
    (u v q : PhaseVec (Fin m))
    (hq : phaseContract n (T (Complex.I • phaseNormal ξ u - phaseNormal n v)) = q) :
    (oneMode T n ξ).generator (u, q) =
      (v, Complex.I • phaseContract ξ (T (Complex.I • phaseNormal ξ u - phaseNormal n v))) := by
  let o := oneMode T n ξ
  have hlo : o.IsLayer K := hl
  have hW : o.slope (u, q) = v := by
    have hnormal : ContinuousLinearMap.adjoint (normalMap n) (T (Complex.I • normalMap ξ u)) -
        ContinuousLinearMap.adjoint (normalMap n) (T (normalMap n v)) = q := by
      rw [← map_sub, ← map_sub, BallLimit.adjoint_normalMap]
      exact hq
    have he : o.block (o.slope (u, q)) = o.block v := by
      simp only [LayerOps.slope, comp_apply, RegLayer.block_inverse hlo hK, sub_apply, coe_fst', coe_snd']
      change ContinuousLinearMap.adjoint (normalMap n) (T (Complex.I • normalMap ξ u)) - q =
        ContinuousLinearMap.adjoint (normalMap n) (T (normalMap n v))
      rwa [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add]
    obtain ⟨e, he'⟩ := RegLayer.exists_block_equiv hl hK
    apply e.injective
    exact (DFunLike.congr_fun he' _).trans (he.trans (DFunLike.congr_fun he' _).symm)
  have hQ : o.flux (u, q) = T (Complex.I • phaseNormal ξ u - phaseNormal n v) := by
    simp only [LayerOps.flux, LayerOps.gradient, comp_apply, sub_apply, coe_fst', hW]
    rfl
  apply Prod.ext
  · change (0 : PhaseVec (Fin m)) +
      ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ _) (o.slope (u, q)) = v
    rw [adjoint_id, id_apply, zero_add, hW]
  · change (0 : PhaseVec (Fin m)) -
      ContinuousLinearMap.adjoint (Complex.I • normalMap ξ) (o.flux (u, q)) = _
    rw [hQ, zero_sub, map_smulₛₗ, Complex.conj_I, smul_apply, neg_smul, neg_neg,
      BallLimit.adjoint_normalMap]

public theorem mode_generator_components {T : PhaseGrad d m →L[ℂ] PhaseGrad d m}
    (n ξ : Point d) (z : PhaseVec (Fin m) × PhaseVec (Fin m)) :
    let o := oneMode T n ξ
    o.generator z = (o.slope z, Complex.I • phaseContract ξ (o.flux z)) := by
  intro o
  apply Prod.ext
  · change 0 + (ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ _)) (o.slope z) = o.slope z
    rw [adjoint_id, id_apply, zero_add]
  · change 0 - (ContinuousLinearMap.adjoint (Complex.I • normalMap ξ)) (o.flux z) = _
    rw [zero_sub, map_smulₛₗ, Complex.conj_I, smul_apply, neg_smul, neg_neg,
      BallLimit.adjoint_normalMap]

public theorem mode_normal_flux {K : ℝ} {T : PhaseGrad d m →L[ℂ] PhaseGrad d m}
    {n ξ : Point d} (hK : 0 < K) (hl : (oneMode T n ξ).IsLayer K)
    (z : PhaseVec (Fin m) × PhaseVec (Fin m)) :
    phaseContract n ((oneMode T n ξ).flux z) = z.2 := by
  let o := oneMode T n ξ
  have hlo : o.IsLayer K := hl
  change phaseContract n (o.flux z) = z.2
  rw [← BallLimit.adjoint_normalMap]
  change (ContinuousLinearMap.adjoint o.normal) (o.coeff (o.tangent z.1 - o.normal (o.slope z))) = z.2
  rw [map_sub, map_sub]
  change (ContinuousLinearMap.adjoint o.normal) (o.coeff (o.tangent z.1)) - o.block (o.slope z) = z.2
  simp only [LayerOps.slope, comp_apply, sub_apply, coe_fst', coe_snd', RegLayer.block_inverse hlo hK]
  change _ - (_ - z.2) = z.2
  abel

public theorem forward_propagator {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] {K : ℝ} {A : U × U →L[ℂ] U × U}
    (hK : 2 ≤ K) (hA : GraphDissipative K⁻¹ K A) :
    ∃ B > (0 : ℝ), (forwardGraph A).IsInvertible ∧
      ∀ t : ℝ, 0 ≤ t →
        ‖NormedSpace.exp ((t : ℂ) • graphGenerator A (forwardGraph A))‖ ≤ B * Real.exp (-(t / B)) := by
  obtain ⟨c, hsplit⟩ := RegGraphSplit.proof
  obtain ⟨X, X', Y, Y', Z, hX, _, hinv, _, _, _, _, _, hpos, hflow⟩ := hsplit U K A hK hA
  have heq : forwardGraph A = X := Ball.forwardGraph_eq hK hA hX
    (fun u => (by positivity : 0 ≤ (K ^ c)⁻¹ * ‖u‖ ^ 2).trans (hpos u).1)
  rw [heq]
  refine ⟨K ^ c, by positivity, IsInvertible.of_inverse (g := X') ?_ ?_, fun t ht => (hflow t ht).1⟩
  · exact ContinuousLinearMap.ext fun u => (hinv u).2.1
  · exact ContinuousLinearMap.ext fun u => (hinv u).1

end BoundaryLayers.SlowSolutionProof
