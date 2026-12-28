/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Layer.Basic

/-! The energy identity and the dissipativity of the evolution of a finite layer
(first step for the energy graphs). -/

open ContinuousLinearMap

namespace BoundaryLayers

namespace RegLayer

variable {U W G : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {o : LayerOps U W G} {K : ℝ}

omit [CompleteSpace U] in
theorem adjoint_normal_flux [FiniteDimensional ℂ W] (h : o.IsLayer K) (hK : 0 < K) (z : U × U) :
    adjoint o.normal (o.flux z) = o.embed z.2 := by
  have hs : o.block (o.slope z) = adjoint o.normal (o.coeff (o.tangent z.1)) - o.embed z.2 := by
    rw [show o.slope z = inverse o.block
      (adjoint o.normal (o.coeff (o.tangent z.1)) - o.embed z.2) from rfl, block_inverse h hK]
  rw [show o.flux z = o.coeff (o.tangent z.1 - o.normal (o.slope z)) from rfl, map_sub, map_sub,
    show adjoint o.normal (o.coeff (o.normal (o.slope z))) = o.block (o.slope z) from rfl, hs,
    sub_sub_cancel]

omit [CompleteSpace U] in
theorem norm_gradient_sq (h : o.IsLayer K) (z : U × U) :
    ‖o.gradient z‖ ^ 2 = ‖o.tangent z.1‖ ^ 2 + ‖o.slope z‖ ^ 2 := by
  have h0 : inner ℂ (o.tangent z.1) (o.normal (o.slope z)) = 0 :=
    inner_eq_zero_symm.1 (h.orthogonal _ _)
  rw [show o.gradient z = o.tangent z.1 - o.normal (o.slope z) from rfl,
    norm_sub_sq (𝕜 := ℂ), h0, h.normal_norm]
  simp

theorem energy [FiniteDimensional ℂ W] (h : o.IsLayer K) (hK : 0 < K) (z : U × U) :
    (inner ℂ (o.generator z).1 z.2).re + (inner ℂ z.1 (o.generator z).2).re =
      -(inner ℂ (o.gradient z) (o.flux z)).re := by
  have h1 : (o.generator z).1 = o.phase z.1 + adjoint o.embed (o.slope z) := rfl
  have h2 : (o.generator z).2 = o.phase z.2 - adjoint o.tangent (o.flux z) := rfl
  have h3 : inner ℂ (o.slope z) (o.embed z.2) = inner ℂ (o.normal (o.slope z)) (o.flux z) := by
    rw [← adjoint_normal_flux h hK, adjoint_inner_right]
  have h4 : inner ℂ (o.gradient z) (o.flux z) =
      inner ℂ (o.tangent z.1) (o.flux z) - inner ℂ (o.normal (o.slope z)) (o.flux z) :=
    inner_sub_left _ _ _
  rw [h1, h2, inner_add_left, inner_sub_right, adjoint_inner_left, adjoint_inner_right, h3, h4,
    h.skew]
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re]
  ring

omit [CompleteSpace U] in
theorem norm_slope_apply [FiniteDimensional ℂ W] (h : o.IsLayer K) (hK : 2 ≤ K) (z : U × U) :
    ‖o.slope z‖ ≤ K ^ 4 * ‖z‖ := by
  have hK0 : (0 : ℝ) < K := by linarith
  have hz1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have hz2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have hv : ‖adjoint o.normal (o.coeff (o.tangent z.1)) - o.embed z.2‖ ≤ K ^ 3 * ‖z‖ := by
    have ht : ‖o.tangent z.1‖ ≤ K * ‖z‖ :=
      (o.tangent.le_of_opNorm_le h.tangent_le _).trans (by gcongr)
    have hc : ‖adjoint o.normal (o.coeff (o.tangent z.1))‖ ≤ K * (K * ‖z‖) :=
      (norm_adjoint_normal_apply h _).trans
        ((o.coeff.le_of_opNorm_le h.coeff_le _).trans (by gcongr))
    have h3 : K * K + 1 ≤ K ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hK (sq_nonneg K)]
    refine (norm_sub_le _ _).trans ?_
    rw [h.embed_norm]
    calc _ ≤ K * (K * ‖z‖) + ‖z‖ := add_le_add hc hz2
      _ = (K * K + 1) * ‖z‖ := by ring
      _ ≤ K ^ 3 * ‖z‖ := by gcongr
  refine ((inverse o.block).le_of_opNorm_le (norm_inverse_block h hK0) _).trans ?_
  calc _ ≤ K * (K ^ 3 * ‖z‖) := mul_le_mul_of_nonneg_left hv hK0.le
    _ = K ^ 4 * ‖z‖ := by ring

theorem norm_generator_le [FiniteDimensional ℂ W] (h : o.IsLayer K) (hK : 2 ≤ K) :
    ‖o.generator‖ ≤ K ^ 10 := by
  have hK0 : (0 : ℝ) < K := by linarith
  have hK1 : (1 : ℝ) ≤ K := by linarith
  refine opNorm_le_bound _ (by positivity) fun z => ?_
  have hz1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have hz2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
  have hs := norm_slope_apply h hK z
  have hg : ‖o.gradient z‖ ≤ K ^ 5 * ‖z‖ := by
    have ht : ‖o.tangent z.1‖ ≤ K * ‖z‖ :=
      (o.tangent.le_of_opNorm_le h.tangent_le _).trans (by gcongr)
    have h5 : K + K ^ 4 ≤ K ^ 5 := by
      have h1 : K ≤ K ^ 4 := le_self_pow₀ hK1 (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hK (pow_nonneg hK0.le 4)]
    change ‖o.tangent z.1 - o.normal (o.slope z)‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [h.normal_norm]
    calc _ ≤ K * ‖z‖ + K ^ 4 * ‖z‖ := add_le_add ht hs
      _ = (K + K ^ 4) * ‖z‖ := by ring
      _ ≤ K ^ 5 * ‖z‖ := by gcongr
  have hf : ‖o.flux z‖ ≤ K ^ 6 * ‖z‖ := by
    refine (o.coeff.le_of_opNorm_le h.coeff_le _).trans ?_
    calc _ ≤ K * (K ^ 5 * ‖z‖) := mul_le_mul_of_nonneg_left hg hK0.le
      _ = K ^ 6 * ‖z‖ := by ring
  have h10 : K + K ^ 7 ≤ K ^ 10 := by
    have h1 : K ≤ K ^ 7 := le_self_pow₀ hK1 (by norm_num)
    have h2 : K ^ 8 ≤ K ^ 10 := pow_le_pow_right₀ hK1 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hK (pow_nonneg hK0.le 7)]
  have h47 : K ^ 4 ≤ K ^ 7 := pow_le_pow_right₀ hK1 (by norm_num)
  have hp : ∀ u : U, ‖u‖ ≤ ‖z‖ → ‖o.phase u‖ ≤ K * ‖z‖ := fun u hu =>
    (o.phase.le_of_opNorm_le h.phase_le _).trans (by gcongr)
  have hA : ‖(o.generator z).1‖ ≤ K ^ 10 * ‖z‖ := by
    have he : ‖adjoint o.embed (o.slope z)‖ ≤ K ^ 4 * ‖z‖ := by
      refine ((adjoint o.embed).le_of_opNorm_le (c := 1) ?_ _).trans (by rwa [one_mul])
      rw [LinearIsometryEquiv.norm_map]
      exact norm_embed_le h
    refine (norm_add_le (o.phase z.1) (adjoint o.embed (o.slope z))).trans ?_
    calc _ ≤ K * ‖z‖ + K ^ 4 * ‖z‖ := add_le_add (hp _ hz1) he
      _ = (K + K ^ 4) * ‖z‖ := by ring
      _ ≤ K ^ 10 * ‖z‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        linarith
  have hB : ‖(o.generator z).2‖ ≤ K ^ 10 * ‖z‖ := by
    have ht : ‖adjoint o.tangent (o.flux z)‖ ≤ K ^ 7 * ‖z‖ := by
      refine ((adjoint o.tangent).le_of_opNorm_le (c := K) ?_ _).trans ?_
      · rw [LinearIsometryEquiv.norm_map]
        exact h.tangent_le
      · calc _ ≤ K * (K ^ 6 * ‖z‖) := mul_le_mul_of_nonneg_left hf hK0.le
          _ = K ^ 7 * ‖z‖ := by ring
    refine (norm_sub_le (o.phase z.2) (adjoint o.tangent (o.flux z))).trans ?_
    calc _ ≤ K * ‖z‖ + K ^ 7 * ‖z‖ := add_le_add (hp _ hz2) ht
      _ = (K + K ^ 7) * ‖z‖ := by ring
      _ ≤ K ^ 10 * ‖z‖ := by gcongr
  exact max_le hA hB

end RegLayer

open RegLayer

public theorem RegLayerIdentity.proof : RegLayerIdentity.Stmt := by
  intro U W G _ _ _ _ _ _ _ _ _ _ _ _ o K hK h z
  have hK0 : (0 : ℝ) < K := by linarith
  exact ⟨adjoint_normal_flux h hK0 z, norm_gradient_sq h z, energy h hK0 z⟩

public theorem RegLayerDissipative.proof : RegLayerDissipative.Stmt := by
  refine ⟨10, by norm_num, ?_⟩
  intro U W G _ _ _ _ _ _ _ _ _ _ _ _ o K hK h ha
  have hK0 : (0 : ℝ) < K := by linarith
  have hK1 : (1 : ℝ) ≤ K := by linarith
  refine ⟨norm_generator_le h hK, fun z => ?_⟩
  rw [energy h hK0, neg_le_neg_iff]
  refine le_trans ?_ (h.accretive (o.gradient z))
  have hsq := norm_gradient_sq h z
  have hu : ‖z.1‖ ≤ K * ‖o.gradient z‖ := by
    have h1 : ‖o.tangent z.1‖ ≤ ‖o.gradient z‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [hsq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have h2 := (ha z.1).trans h1
    rwa [inv_mul_le_iff₀ hK0] at h2
  have hv : ‖z.2‖ ≤ K * ‖o.gradient z‖ := by
    rw [← h.embed_norm, ← adjoint_normal_flux h hK0]
    exact (norm_adjoint_normal_apply h _).trans (o.coeff.le_of_opNorm_le h.coeff_le _)
  have hsum : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ K ^ 3 * ‖o.gradient z‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
    calc _ ≤ (K * ‖o.gradient z‖) ^ 2 + (K * ‖o.gradient z‖) ^ 2 := add_le_add h1 h2
      _ = 2 * K ^ 2 * ‖o.gradient z‖ ^ 2 := by ring
      _ ≤ K * K ^ 2 * ‖o.gradient z‖ ^ 2 := by gcongr
      _ = K ^ 3 * ‖o.gradient z‖ ^ 2 := by ring
  rw [inv_mul_le_iff₀ (by positivity)]
  refine hsum.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc K ^ 3 ≤ K ^ 9 := pow_le_pow_right₀ hK1 (by norm_num)
    _ = K ^ 10 * K⁻¹ := by field_simp

end BoundaryLayers
