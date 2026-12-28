/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Tail
public import BoundaryLayers.Proofs.Regularity.Ball.Output
public import BoundaryLayers.Proofs.Regularity.BallLimit.Arrays

/-! Identification of the limiting one-mode graph. -/

open ContinuousLinearMap

namespace BoundaryLayers.RegSlowBlock

variable {d m : ℕ} {T : PhaseGrad d m →L[ℂ] PhaseGrad d m}
  {ν b : Point d} {ell M K : ℝ}

private theorem oneMode_layer (hT : PhaseAccretive ell M T) (hK : 2 ≤ K) (hM : M ≤ K)
    (hell : K⁻¹ ≤ ell) (hn : ‖ν‖ = 1) (hb : ‖b‖ ≤ K) (hnb : inner ℝ ν b = 0) :
    (oneMode T ν b).IsLayer K := by
  refine ⟨fun w => ?_, fun _ => rfl, fun w u => ?_, fun u v => ?_,
    ?_, ?_, hT.1.trans hM, fun E => ?_⟩
  · change ‖normalMap ν w‖ = ‖w‖
    rw [Ball.normal_norm, hn, one_mul]
  · change inner ℂ (normalMap ν w) ((Complex.I • normalMap b) u) = 0
    rw [smul_apply, inner_smul_right, Ball.normal_inner, hnb]
    simp
  · simp [oneMode]
  · simpa [oneMode] using (show 0 ≤ K by linarith)
  · change ‖Complex.I • normalMap (m := m) b‖ ≤ K
    simpa only [norm_smul, Complex.norm_I, one_mul] using (Ball.normalMap_norm_le (m := m) b).trans hb
  · exact (mul_le_mul_of_nonneg_right hell (sq_nonneg _)).trans (hT.2 E)

private theorem oneMode_eq_graph (hT : PhaseAccretive ell M T) (hell : 0 < ell)
    (hn : ‖ν‖ = 1) (hb : b ≠ 0) (hnb : inner ℝ ν b = 0)
    {X : PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m)}
    (hX : GraphInvariant (oneMode T ν b).generator X)
    (hE : ∀ v, 0 ≤ (inner ℂ v (X v)).re) :
    symbol T ν b = X := by
  let K := max 2 (max M (max ell⁻¹ (max ‖b‖ ‖b‖⁻¹)))
  have hK : 2 ≤ K := le_max_left _ _
  have hM : M ≤ K := le_max_of_le_right (le_max_left _ _)
  have hℓ : ell⁻¹ ≤ K := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hbK : ‖b‖ ≤ K := le_max_of_le_right
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hbi : ‖b‖⁻¹ ≤ K := le_max_of_le_right
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hK0 : 0 < K := by linarith
  have hpb : K⁻¹ ≤ ‖b‖ := inv_le_of_inv_le₀ (norm_pos_iff.mpr hb) hbi
  have hlayer := oneMode_layer hT hK hM (inv_le_of_inv_le₀ hell hℓ) hn hbK hnb
  have hact : (oneMode T ν b).Active K := by
    intro v
    change K⁻¹ * ‖v‖ ≤ ‖(Complex.I • normalMap b) v‖
    rw [smul_apply, norm_smul, Complex.norm_I, one_mul, Ball.normal_norm]
    gcongr
  obtain ⟨c, hc, hd⟩ := RegLayerDissipative.proof
  have hpow : 2 ≤ K ^ c := hK.trans (le_self_pow₀ (by linarith) (by omega))
  exact Ball.forwardGraph_eq hpow (hd _ _ _ _ K hK hlayer hact) hX hE

public theorem symbol_of_mode_equations (hT : PhaseAccretive ell M T) (hell : 0 < ell)
    (hn : ‖ν‖ = 1) (hb : b ≠ 0) (hnb : inner ℝ ν b = 0)
    (X : PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m))
    (hE : ∀ v, 0 ≤ (inner ℂ v (X v)).re)
    (hm : ∀ v, ∃ w, let E := Complex.I • phaseNormal b v - phaseNormal ν w
      phaseContract ν (T E) = X v ∧ Complex.I • phaseContract b (T E) = X w) :
    symbol T ν b = X := by
  let o := oneMode T ν b
  let K := max 2 (max M (max ell⁻¹ ‖b‖))
  have hK : 2 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  have hl : o.IsLayer K := oneMode_layer hT hK (le_max_of_le_right (le_max_left _ _))
    (inv_le_of_inv_le₀ hell (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
    hn (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) hnb
  refine oneMode_eq_graph hT hell hn hb hnb ?_ hE
  intro v
  obtain ⟨w, hnormal, htangent⟩ := hm v
  let z := (v, X v)
  have hW : o.slope z = w := by
    have he : o.block (o.slope z) = o.block w := by
      simp only [LayerOps.slope, comp_apply, RegLayer.block_inverse hl hK0,
        sub_apply, coe_fst', coe_snd']
      change ContinuousLinearMap.adjoint (normalMap ν) (T (Complex.I • normalMap b v)) - X v =
        ContinuousLinearMap.adjoint (normalMap ν) (T (normalMap ν w))
      have h : ContinuousLinearMap.adjoint (normalMap ν) (T (Complex.I • normalMap b v)) -
          ContinuousLinearMap.adjoint (normalMap ν) (T (normalMap ν w)) = X v := by
        rw [← map_sub, ← map_sub, BallLimit.adjoint_normalMap]
        exact hnormal
      exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))
    obtain ⟨e, he'⟩ := RegLayer.exists_block_equiv hl hK0
    apply e.injective
    exact DFunLike.congr_fun he' _ |>.trans (he.trans (DFunLike.congr_fun he' _).symm)
  have hQ : o.flux z = T (Complex.I • phaseNormal b v - phaseNormal ν w) := by
    simp only [LayerOps.flux, LayerOps.gradient, comp_apply, sub_apply, coe_fst', hW]
    rfl
  have h₁ : (o.generator z).1 = w := by
    change (0 : PhaseVec (Fin m)) +
      ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ _) (o.slope z) = w
    rw [adjoint_id, id_apply, zero_add, hW]
  have h₂ : (o.generator z).2 = Complex.I • phaseContract b
      (T (Complex.I • phaseNormal b v - phaseNormal ν w)) := by
    change (0 : PhaseVec (Fin m)) -
      ContinuousLinearMap.adjoint (Complex.I • normalMap b) (o.flux z) = _
    rw [hQ, zero_sub, map_smulₛₗ, Complex.conj_I, smul_apply, neg_smul, neg_neg,
      BallLimit.adjoint_normalMap]
  change (o.generator z).2 = X (o.generator z).1
  rw [h₁, h₂]
  exact htangent

public theorem symbol_scaled_of_mode_equations (hT : PhaseAccretive ell M T) (hell : 0 < ell)
    (hn : ‖ν‖ = 1) (hb : b ≠ 0) (hnb : inner ℝ ν b = 0) {p : ℝ} (hp : 0 < p)
    (X : PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m))
    (hE : ∀ v, 0 ≤ (inner ℂ v (X v)).re)
    (hm : ∀ v, ∃ w, let E := Complex.I • phaseNormal (p • b) v - phaseNormal ν w
      phaseContract ν (T E) = X v ∧ Complex.I • phaseContract (p • b) (T E) = X w)
    (hN : ∀ (a : ℝ) (u : PhaseVec (Fin m)), phaseNormal (a • b) u = (a : ℂ) • phaseNormal b u)
    (hC : ∀ (a : ℝ) (E : PhaseGrad d m), phaseContract (a • b) E = (a : ℂ) • phaseContract b E) :
    X = (p : ℂ) • symbol T ν b := by
  let s : ℂ := (p : ℂ)⁻¹
  have hp' : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hsp : s * (p : ℂ) = 1 := inv_mul_cancel₀ hp'
  have hps : (p : ℂ) * s = 1 := mul_inv_cancel₀ hp'
  have hX : symbol T ν b = s • X := by
    refine symbol_of_mode_equations hT hell hn hb hnb _ ?_ ?_
    · intro v
      rw [smul_apply, inner_smul_right]
      change 0 ≤ (((p : ℂ)⁻¹) * inner ℂ v (X v)).re
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
      exact mul_nonneg (inv_nonneg.mpr hp.le) (hE v)
    · intro v
      obtain ⟨w, h₁, h₂⟩ := hm v
      let E := Complex.I • phaseNormal (p • b) v - phaseNormal ν w
      change phaseContract ν (T E) = X v at h₁
      change Complex.I • phaseContract (p • b) (T E) = X w at h₂
      have hEscaled : Complex.I • phaseNormal b v - phaseNormal ν (s • w) = s • E := by
        change Complex.I • phaseNormal b v - normalMap ν (s • w) = s • E
        rw [map_smul]
        dsimp only [E]
        rw [hN, smul_sub, smul_comm Complex.I (p : ℂ), smul_smul, hsp, one_smul]
        rfl
      refine ⟨s • w, ?_, ?_⟩
      · rw [hEscaled, map_smul, ← BallLimit.adjoint_normalMap, map_smul,
          BallLimit.adjoint_normalMap, h₁, smul_apply]
      · rw [hEscaled, map_smul, ← BallLimit.adjoint_normalMap, map_smul,
          BallLimit.adjoint_normalMap, smul_comm Complex.I s, smul_apply, map_smul]
        congr 1
        rw [← h₂, hC, smul_comm Complex.I (p : ℂ), smul_smul, hsp, one_smul]
  rw [hX, smul_smul, hps, one_smul]

end BoundaryLayers.RegSlowBlock
