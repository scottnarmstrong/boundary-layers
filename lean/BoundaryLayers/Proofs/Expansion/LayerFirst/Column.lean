/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Layers
import BoundaryLayers.Proofs.Expansion.JetCalculus.Basic

/-! All layers of one piece, by induction from the first and the next layer. Expansion paper, Proposition 6.1. -/

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.LayerFirst

variable {d m : ℕ} {Ω : SmoothDomain d} {col : Collar Ω}

private theorem weight_anti {T t : ℝ} (hT : 1 ≤ T) (ht : 0 ≤ t) {M M' : ℕ} (h : M ≤ M') :
    layerWeight T M' t ≤ layerWeight T M t := by
  have h1 : 1 ≤ 1 + t / T := le_add_of_nonneg_right (div_nonneg ht (zero_le_one.trans hT))
  exact inv_anti₀ (pow_pos (zero_lt_one.trans_le h1) _) (pow_le_pow_right₀ h1 h)

private theorem weight_pos {T t : ℝ} (hT : 1 ≤ T) (ht : 0 ≤ t) (M : ℕ) : 0 < layerWeight T M t := by
  have h1 : 1 ≤ 1 + t / T := le_add_of_nonneg_right (div_nonneg ht (zero_le_one.trans hT))
  exact inv_pos.2 (pow_pos (zero_lt_one.trans_le h1) _)

/-- Bounds of a layer may be weakened: fewer derivatives, less decay, a larger constant. -/
private theorem stepBounds_mono {ν : Point d} {lam T Θ Θ' : ℝ} {r r' M M' : ℕ} {Z : LayerField d m}
    {Q : Fin d → LayerField d m} (hT : 1 ≤ T) (h : StepBounds col ν lam T r' M' Θ Z Q) (hr : r ≤ r')
    (hM : M ≤ M') (hΘ : Θ ≤ Θ') : StepBounds col ν lam T r M Θ' Z Q := by
  have key : ∀ z ∈ layerSet col, 0 ≤ Θ := by
    intro z hz
    have := JetBound.nonneg h.value hz
    exact nonneg_of_mul_nonneg_left this (weight_pos hT hz.2 _)
  have le : ∀ z ∈ layerSet col, Θ * layerWeight T M' z.2.2 ≤ Θ' * layerWeight T M z.2.2 := by
    intro z hz
    exact mul_le_mul hΘ (weight_anti hT hz.2 hM) (weight_pos hT hz.2 _).le ((key z hz).trans hΘ)
  have le' : ∀ z ∈ layerSet col, Θ * layerWeight T M' z.2.2 / (1 + z.2.2) ≤
      Θ' * layerWeight T M z.2.2 / (1 + z.2.2) := by
    intro z hz
    have : (0 : ℝ) ≤ 1 + z.2.2 := add_nonneg zero_le_one hz.2
    exact div_le_div_of_nonneg_right (le z hz) this
  exact ⟨(JetBound.of_le h.value hr).mono le, fun i => (JetBound.of_le (h.gradient i) hr).mono le',
    fun i => (JetBound.of_le (h.flux i) hr).mono le'⟩

private theorem const_mono {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {L : E →L[ℝ] E} {r : ℕ} {S : Set E} {B B' : ℝ} {u : E → F}
    (h : JetBound L r S (fun _ => B) u) (hB : 0 ≤ B → B ≤ B') : JetBound L r S (fun _ => B') u :=
  h.mono fun _ hz => hB (JetBound.nonneg h hz)

end BoundaryLayers.LayerFirst

namespace BoundaryLayers

open LayerFirst

public theorem Expansion.LayerColumn.of_inputs (hF : Expansion.LayerFirst.Stmt)
    (hN : Expansion.LayerNext.Stmt) : Expansion.LayerColumn.Stmt := by
  intro d m Ω col ell hd hell σ n
  induction n with
  | zero =>
    intro r M
    obtain ⟨k, hk⟩ := hF Ω col ell hd hell σ r M
    refine ⟨k, fun M₀ H hM₀ hH => ?_⟩
    obtain ⟨C, hC, h1⟩ := hk M₀ H hM₀ hH
    refine ⟨C, hC, fun A he hs hc q S ν T hP h Θ hh hb => ?_⟩
    obtain ⟨W, Z, Q, b, hL, hZ, hQ, hbt, hbf, hbb, hSt⟩ := h1 A he hs hc q S ν T hP h Θ hh hb
    refine ⟨fun _ => W, fun _ => Z, fun _ => Q, fun _ => b, fun j hj => ?_⟩
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    simp only [ite_true, previous, le_refl, pow_zero, mul_one]
    exact ⟨hL, hZ, hQ, hbt, hbf, hbb, hSt⟩
  | succ n ih =>
    intro r M
    obtain ⟨kN, hkN⟩ := hN Ω col ell hd hell σ r M
    obtain ⟨kI, hkI⟩ := ih (max r kN) (M + 4)
    refine ⟨max kI kN, fun M₀ H hM₀ hH => ?_⟩
    obtain ⟨C₁, hC₁, h1⟩ := hkI M₀ H hM₀ hH
    obtain ⟨C₂, hC₂, h2⟩ := hkN M₀ H hM₀ hH
    refine ⟨C₁ + C₂ * C₁, by positivity, fun A he hs hc q S ν T hP h Θ hh hb => ?_⟩
    have hcI : CoefficientBound kI M₀ A := fun r' hr' => hc r' (hr'.trans (le_max_left _ _))
    have hcN : CoefficientBound kN M₀ A := fun r' hr' => hc r' (hr'.trans (le_max_right _ _))
    obtain ⟨W, Z, Q, b, hI⟩ := h1 A he hs hcI q S ν T hP h Θ hh (hb.of_le (le_max_left _ _))
    have hq : 0 < q := hP.q_mem.1
    have hT : 1 ≤ T := hP.scale.1
    have hIn := hI n le_rfl
    have hStn := hIn.2.2.2.2.2.2
    have hprev : StepBounds col ν (q ^ 3 * T) T kN (M + 4) (C₁ * q ^ n * Θ) (Z n) (Q n) :=
      stepBounds_mono hT hStn (le_max_right _ _) le_rfl le_rfl
    obtain ⟨W', Z', Q', b', hL, hZ, hQ, hbt, hbf, hbb, hSt⟩ :=
      h2 A he hs hcN q S ν T hP (Z n) (Q n) (C₁ * q ^ n * Θ) hIn.2.1 hIn.2.2.1 hprev
    have hprevZ : ∀ j ≤ n + 1, previous 0 (Function.update Z (n + 1) Z') j = previous 0 Z j := by
      intro j hj
      unfold previous
      split_ifs with h0
      · rfl
      · rw [Function.update_of_ne (by omega)]
    have hprevQ : ∀ j ≤ n + 1, previous 0 (Function.update Q (n + 1) Q') j = previous 0 Q j := by
      intro j hj
      unfold previous
      split_ifs with h0
      · rfl
      · rw [Function.update_of_ne (by omega)]
    refine ⟨Function.update W (n + 1) W', Function.update Z (n + 1) Z', Function.update Q (n + 1) Q',
      Function.update b (n + 1) b', fun j hj => ?_⟩
    rw [hprevZ j hj, hprevQ j hj]
    rcases eq_or_lt_of_le hj with rfl | hlt
    · have eZ : previous 0 Z (n + 1) = Z n := by simp [previous]
      have eQ : previous 0 Q (n + 1) = Q n := by simp [previous]
      simp only [Function.update_self, eZ, eQ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      have hΘ : 0 ≤ C₂ * q * (C₁ * q ^ n * Θ) →
          C₂ * q * (C₁ * q ^ n * Θ) ≤ (C₁ + C₂ * C₁) * q ^ (n + 1) * Θ := by
        intro h0
        have e : C₂ * q * (C₁ * q ^ n * Θ) = C₂ * C₁ * (q ^ (n + 1) * Θ) := by ring
        rw [e] at h0 ⊢
        have h3 : 0 ≤ q ^ (n + 1) * Θ := nonneg_of_mul_nonneg_right h0 (mul_pos hC₂ hC₁)
        rw [mul_assoc (C₁ + C₂ * C₁)]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) h3
      refine ⟨hL, hZ, hQ, hbt, hbf, const_mono hbb hΘ, ?_⟩
      -- the flux and gradient bounds with the common constant
      by_cases h0 : (layerSet col).Nonempty
      · obtain ⟨z, hz⟩ := h0
        have h4 := nonneg_of_mul_nonneg_left (JetBound.nonneg hSt.value hz) (weight_pos hT hz.2 _)
        exact stepBounds_mono hT hSt le_rfl le_rfl (hΘ h4)
      · have hv : ∀ {F : LayerField d m} {L : Point d × Point d × ℝ →L[ℝ] Point d × Point d × ℝ}
            {B : Point d × Point d × ℝ → ℝ}, JetBound L r (layerSet col) B F :=
          fun i _ z hz => (h0 ⟨z, hz⟩).elim
        exact ⟨hv, fun _ => hv, fun _ => hv⟩
    · have hjn : j ≤ n := by omega
      have hne : j ≠ n + 1 := by omega
      simp only [Function.update_of_ne hne]
      obtain ⟨hL', hZ', hQ', hbt', hbf', hbb', hSt'⟩ := hI j hjn
      have hΘ : 0 ≤ C₁ * q ^ j * Θ → C₁ * q ^ j * Θ ≤ (C₁ + C₂ * C₁) * q ^ j * Θ := by
        intro h0
        rw [mul_assoc] at h0
        have h3 : 0 ≤ q ^ j * Θ := nonneg_of_mul_nonneg_right h0 hC₁
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_pos hC₂ hC₁).le) h3
      refine ⟨hL', hZ', hQ', hbt', hbf', const_mono (hbb'.of_le (le_max_left _ _)) hΘ, ?_⟩
      by_cases h0 : (layerSet col).Nonempty
      · obtain ⟨z, hz⟩ := h0
        have h4 := nonneg_of_mul_nonneg_left (JetBound.nonneg hSt'.value hz) (weight_pos hT hz.2 _)
        exact stepBounds_mono hT hSt' (le_max_left _ _) (by omega) (hΘ h4)
      · have hv : ∀ {F : LayerField d m} {L : Point d × Point d × ℝ →L[ℝ] Point d × Point d × ℝ}
            {B : Point d × Point d × ℝ → ℝ}, JetBound L r (layerSet col) B F :=
          fun i _ z hz => (h0 ⟨z, hz⟩).elim
        exact ⟨hv, fun _ => hv, fun _ => hv⟩

end BoundaryLayers
