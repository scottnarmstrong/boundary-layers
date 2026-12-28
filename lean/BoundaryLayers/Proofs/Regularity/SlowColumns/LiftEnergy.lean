/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowColumns.Lift

/-! Coercivity of the normalized invariant lift in the slow-pair lemma. -/

noncomputable section

namespace BoundaryLayers.SlowColumns

open ContinuousLinearMap

local notation "adj" => ContinuousLinearMap.adjoint

variable {σ V F U W G : Type} [Fintype σ] [DecidableEq σ]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

variable (slow : σ → V →L[ℂ] U) (fast : F →L[ℂ] U) (j : σ)
  (o : LayerOps U W G)

local notation "LJ" => (V × V →L[ℂ] Complement V F j)

public theorem normalizedCorrection_flux_lower (h : PoleSplit slow fast) (Y : LJ) (z : V × V) :
    ‖z.2‖ ≤ ‖(normalizedCorrection slow fast j Y z).2‖ := by
  have hn : ‖slow j‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v => by rw [h.slow_norm, one_mul]
  rw [← (normalizedCorrection_chosen slow fast j h Y z).2]
  refine ((adj (slow j)).le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) hn

omit [CompleteSpace V] [CompleteSpace F] [CompleteSpace U] [CompleteSpace W] [CompleteSpace G] in
public theorem normalizedCorrection_tangent_orthogonal
    (τs : σ → V →L[ℂ] G) (ρ : ℝ) (Y : LJ) (z : V × V)
    (ht : ∀ k v, o.tangent (slow k v) = (ρ : ℂ) • τs k v)
    (hs : ∀ k ≠ j, ∀ v w, inner ℂ (τs j v) (τs k w) = 0)
    (hf : ∀ v f, inner ℂ (τs j v) (o.tangent (fast f)) = 0) :
    inner ℂ (τs j z.1) (o.tangent (normalizedCorrection slow fast j Y z).1) = 0 := by
  change inner ℂ (τs j z.1) (o.tangent
    (0 + (slowWrite slow j (Y z).1 + fast (Y z).2.1.1))) = _
  simp only [zero_add, map_add, inner_add_right, hf, add_zero, slowWrite, sum_apply,
    comp_apply, proj_apply, map_sum, inner_sum]
  exact Finset.sum_eq_zero fun k _ => by
    rw [ht, inner_smul_right, hs k.1 k.property, mul_zero]

public theorem lift_dissipative_nonzero [FiniteDimensional ℂ W]
    {K c C : ℝ} (hK : 2 ≤ K) (h : o.IsLayer K) (split : PoleSplit slow fast)
    (a : ℝ) (τs : σ → V →L[ℂ] G) (Y : LJ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (hp : ∀ v, o.phase (slow j v) = (Complex.I * (a : ℂ)) • slow j v)
    (ht : ∀ k v, o.tangent (slow k v) = (ρ : ℂ) • τs k v)
    (hτ : ∀ v, K⁻¹ * ‖v‖ ≤ ‖τs j v‖)
    (hn : ∀ v w, inner ℂ (τs j v) (o.normal w) = 0)
    (hs : ∀ k ≠ j, ∀ v w, inner ℂ (τs j v) (τs k w) = 0)
    (hf : ∀ v f, inner ℂ (τs j v) (o.tangent (fast f)) = 0)
    (he : liftEquation slow fast j o (τs j) (Complex.I * (a : ℂ)) (ρ : ℂ) Y = 0)
    (hc : 0 ≤ c) (hcK : 2 * c ≤ (K ^ 4)⁻¹)
    (hD : ‖reducedGenerator o (τs j) (slow j) (normalizedCorrection slow fast j Y)‖ ≤ C)
    (hsmall : 2 * |ρ| * ‖normalizedCorrection slow fast j Y‖ ^ 2 *
      ‖reducedGenerator o (τs j) (slow j) (normalizedCorrection slow fast j Y)‖ ≤ c) :
    GraphDissipative c C (reducedGenerator o (τs j) (slow j) (normalizedCorrection slow fast j Y)) := by
  let L := normalizedCorrection slow fast j Y
  let D := reducedGenerator o (τs j) (slow j) L
  let Z := lift (slow j) (ρ : ℂ) L
  have hZ (w : V × V) : Z w = scaledState (slow j) (ρ : ℂ) w.1 (L w) := by
    change (slow j w.1 + _ • (L w).1, 0 + (ρ : ℂ) • (L w).2) = _
    rw [zero_add]
    rfl
  apply correctedEnergy_dissipative L D hD hc hsmall
  intro z
  have hI : o.generator (Z z) = Z ((Complex.I * (a : ℂ)) • z + (ρ : ℂ) • D z) := by
    simp only [hZ]
    exact liftEquation_intertwines slow fast j o (τs j) h split a ρ Y hp (ht j) he z
  rw [scaledState_energy o (τs j) (slow j) h (by linarith) ρ a hρ Z L D z
    (fun w => (normalizedCorrection_chosen slow fast j split Y w).2) hZ hI (ht j z.1)]
  apply neg_le_neg
  exact (mul_le_mul_of_nonneg_right hcK (by positivity)).trans
    (scaledGradient_coercive o (τs j) z.1 (L z) h hK (hτ _) (hn _)
      (normalizedCorrection_tangent_orthogonal slow fast j o τs ρ Y z ht hs hf)
      (normalizedCorrection_flux_lower slow fast j split Y z))

end BoundaryLayers.SlowColumns
