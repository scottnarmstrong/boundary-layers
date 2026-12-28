/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.FastColumns.PoleLift
import BoundaryLayers.Proofs.Regularity.Graphs.Energy
import all BoundaryLayers.Proofs.Regularity.Layer.Energy

/-! Uniform bounds for the active decomposition and the lifted forward graph. -/

noncomputable section

open ContinuousLinearMap NormedSpace

namespace BoundaryLayers.FastColumns

public theorem pole_data :
    ∃ c : ℕ, ∀ (F U W G : Type)
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
      [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U] [FiniteDimensional ℂ U]
      [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
      (fast : F →L[ℂ] U) (o : LayerOps U W G) (K : ℝ),
      2 ≤ K → o.IsLayer K → (∀ f, ‖fast f‖ = ‖f‖) → (compress fast o).Active K →
      (∀ u, adjoint fast u = 0 → o.tangent u = 0) →
      (∀ u, adjoint fast u = 0 → adjoint fast (o.phase u) = 0) →
      ∃ (X Y Z : F →L[ℂ] F) (P : F →L[ℂ] slowKernel fast),
        GraphInvariant (compress fast o).generator X ∧
        GraphInvariant (compress fast o).generator Y ∧
        (∀ f, Z (X f - Y f) = f ∧ X (Z f) - Y (Z f) = f) ∧
        ‖X‖ ≤ K ^ c ∧ ‖Y‖ ≤ K ^ c ∧ ‖Z‖ ≤ K ^ c ∧ ‖P‖ ≤ K ^ c ∧
        (∀ f, (K ^ c)⁻¹ * ‖f‖ ^ 2 ≤ (inner ℂ f (X f)).re) ∧
        (∀ f, o.generator (fast f + P f, fast (X f)) =
          let g := graphGenerator (compress fast o).generator X f
          (fast g + P g, fast (X g))) ∧
        ∀ t : ℝ, 0 ≤ t →
          ‖exp ((t : ℂ) • graphGenerator (compress fast o).generator X)‖ ≤
            K ^ c * Real.exp (-(t * (K ^ c)⁻¹)) ∧
          ‖exp ((-t : ℂ) • graphGenerator (compress fast o).generator Y)‖ ≤ K ^ c := by
  obtain ⟨m, hm, hLayer⟩ := RegLayerDissipative.proof
  obtain ⟨n, hSplit⟩ := RegGraphSplit.proof
  let c := m * n
  refine ⟨c * 3 + 11, ?_⟩
  intro F U W G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fast o K hK hl hf ha ht hp
  have hK₀ : 0 < K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  let N := (compress fast o).generator
  have hKm : 2 ≤ K ^ m := hK.trans (by simpa using pow_le_pow_right₀ hK₁ hm)
  obtain ⟨X, _, Y, _, Z, hX, hY, hi, hx, _, hy, _, hz, hpos, hexp⟩ :=
    hSplit F (K ^ m) N hKm (hLayer F W G (compress fast o) K hK (compress_isLayer hl hf) ha)
  have hc : (K ^ m) ^ n = K ^ c := (pow_mul K m n).symm
  rw [hc] at hx hy hz hpos hexp
  have hforward (t : ℝ) (ht : 0 ≤ t) :
      ‖exp ((t : ℂ) • graphGenerator N X)‖ ≤ K ^ c * Real.exp (-(K ^ c)⁻¹ * t) := by
    convert (hexp t ht).1 using 2
    congr 1
    rw [div_eq_mul_inv]
    ring
  obtain ⟨P, hP, hLift⟩ :=
    lift_forward_graph hl hf ht hp X hX (pow_nonneg hK₀.le _) (by positivity) hforward
  have hc₁ : 1 ≤ K ^ c := one_le_pow₀ hK₁
  have hmono : K ^ c ≤ K ^ (c * 3 + 11) := pow_le_pow_right₀ hK₁ (by omega)
  have hinv : (K ^ (c * 3 + 11))⁻¹ ≤ (K ^ c)⁻¹ := inv_anti₀ (pow_pos hK₀ _) hmono
  have hP' : ‖P‖ ≤ K ^ (c * 3 + 11) := by
    calc
      _ ≤ K ^ c / (K ^ c)⁻¹ * (2 * ‖o.generator‖ * max 1 ‖X‖) := hP
      _ ≤ K ^ c / (K ^ c)⁻¹ * (K * K ^ 10 * K ^ c) := by
        gcongr
        · exact RegLayer.norm_generator_le hl hK
        · exact max_le hc₁ hx
      _ = _ := by rw [div_inv_eq_mul, pow_add, pow_mul, pow_succ K 10]; ring
  refine ⟨X, Y, Z, P, hX, hY, fun f => ⟨(hi f).2.2.2.2.1, (hi f).2.2.2.2.2⟩,
    hx.trans hmono, hy.trans hmono, hz.trans hmono, hP', ?_, hLift, ?_⟩
  · exact fun f => (mul_le_mul_of_nonneg_right hinv (by positivity)).trans (hpos f).1
  · intro t ht
    constructor
    · refine (hforward t ht).trans ?_
      apply mul_le_mul hmono _ (Real.exp_pos _).le (by positivity)
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_right hinv ht
      rw [mul_comm t]
      linarith
    · refine (hexp t ht).2.trans ?_
      calc
        _ ≤ K ^ c * 1 := by
          gcongr
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ht (by positivity)))
        _ ≤ _ := by simpa using hmono

end BoundaryLayers.FastColumns
