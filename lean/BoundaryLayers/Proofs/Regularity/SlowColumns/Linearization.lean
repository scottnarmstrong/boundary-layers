/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowColumns.Lift
import all BoundaryLayers.Proofs.Regularity.Layer.Energy

/-! Bounds for the inverse linearization of the slow-pair equation. -/

noncomputable section

namespace BoundaryLayers.SlowColumns

open ContinuousLinearMap

variable {σ V F : Type} [Fintype σ] [DecidableEq σ]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {j : σ}

local notation "LJ" => (V × V →L[ℂ] Complement V F j)
local instance : SeminormedAddCommGroup LJ := ContinuousLinearMap.toSeminormedAddCommGroup
local instance : NormedSpace ℂ LJ := ContinuousLinearMap.toNormedSpace
local instance : SeminormedAddCommGroup (LJ →L[ℂ] LJ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup
local instance : NormedSpace ℂ (LJ →L[ℂ] LJ) := ContinuousLinearMap.toNormedSpace

public theorem liftLinear_inverse (m : ℕ) :
    ∃ n : ℕ, ∀ {σ V F U W G : Type} [Fintype σ] [DecidableEq σ]
      [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
      [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
      [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
      [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
      (slow : σ → V →L[ℂ] U) (fast : F →L[ℂ] U) (j : σ)
      (o : LayerOps U W G) (τ : V →L[ℂ] G) (K : ℝ) (a : σ → ℝ),
      2 ≤ K → (Fintype.card σ : ℝ) ≤ K → |a j| ≤ K ^ m →
      o.IsLayer K → PoleSplit slow fast →
      (∀ k v, o.tangent (slow k v) = 0) →
      (∀ k v, o.phase (slow k v) = (Complex.I * (a k : ℂ)) • slow k v) →
      (∀ f, K⁻¹ * ‖f‖ ≤ ‖o.tangent (fast f)‖) →
      (∀ k ≠ j, K⁻¹ ≤ |a k - a j|) →
      let q := liftLinear slow fast j o τ (Complex.I * (a j : ℂ)) 0
      ∃ J : (V × V →L[ℂ] Complement V F j) →L[ℂ] (V × V →L[ℂ] Complement V F j),
        (∀ Y, ‖J Y‖ ≤ K ^ n * ‖Y‖) ∧ (∀ Y, q (J Y) = Y) ∧ (∀ Y, J (q Y) = Y) := by
  obtain ⟨c, _, hc⟩ := RegLayerDissipative.proof
  let b := max 12 (max m (c + 1)) + 1
  refine ⟨b * 8, ?_⟩
  intro σ V F U W G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ slow fast j o τ K a
    hK hcard ha h split ht hp hactive hsep
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hKB : K ≤ K ^ b := by
    simpa only [pow_one] using pow_le_pow_right₀ hK1 (show 1 ≤ b by omega)
  have hgen : ‖complementaryGenerator slow fast j o‖ ≤ K ^ 12 := by
    have hw := norm_writeComplement slow fast j split
    have hr := norm_readComplement slow fast j split
    have hg := RegLayer.norm_generator_le h hK
    calc
      _ ≤ ‖readComplement slow fast j‖ *
        (‖o.generator‖ * ‖writeComplement slow fast j‖) := by
        unfold complementaryGenerator
        exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (K ^ 10 * (K + 1))  := by
        gcongr
        exact hw.trans (by gcongr)
      _ ≤ _ := by
        rw [one_mul, show (12 : ℕ) = 10 + 2 by decide, pow_add]
        gcongr
        nlinarith
  have hsum : ‖complementaryGenerator slow fast j o‖ + |a j| ≤ K ^ b := by
    let d := max 12 (max m (c + 1))
    have hd₁ : 12 ≤ d := le_max_left _ _
    have hd₂ : m ≤ d := (le_max_left _ _).trans (le_max_right _ _)
    calc
      _ ≤ K ^ d + K ^ d := add_le_add (hgen.trans (pow_le_pow_right₀ hK1 hd₁))
        (ha.trans (pow_le_pow_right₀ hK1 hd₂))
      _ = K ^ d * 2 := by ring
      _ ≤ K ^ b := by
        change K ^ d * 2 ≤ K ^ (d + 1)
        rw [pow_succ]
        gcongr
  have hfast : 2 * K ^ c ≤ K ^ b := calc
    _ ≤ K * K ^ c := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = K ^ (c + 1) := by rw [pow_succ, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ hK1 (by omega)
  have hdiss := hc F W G (fastLayer o fast) K hK
    (fastLayer_isLayer h split.fast_norm) (fastLayer_active hactive)
  obtain ⟨N, hN, hNn⟩ := complementaryResolvent slow fast j o hK (hK.trans hKB) h split a
    ht hp hsep hKB hsum c hdiss hfast
  let J := compL ℂ (V × V) (Complement V F j) (Complement V F j) N
  refine ⟨J, ?_, ?_, ?_⟩
  · intro Y
    change ‖N.comp Y‖ ≤ K ^ (b * 8) * ‖Y‖
    rw [pow_mul]
    exact (opNorm_comp_le N Y).trans (mul_le_mul_of_nonneg_right hNn (norm_nonneg _))
  · intro Y
    rw [liftLinear_pole slow fast j o τ split]
    exact ContinuousLinearMap.ext fun z => (hN (Y z)).2
  · intro Y
    rw [liftLinear_pole slow fast j o τ split]
    exact ContinuousLinearMap.ext fun z => (hN (Y z)).1

end BoundaryLayers.SlowColumns
