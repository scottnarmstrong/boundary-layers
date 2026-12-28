/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Order.Interfaces
import all BoundaryLayers.Proofs.Regularity.KernelTools.Synthesis

/-! Fourier synthesis. -/

open Set Filter
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.Order

open KernelTools

public theorem Synthesis.proof : Synthesis := by
  intro D
  let Z : ℝ := latticeSum (D + 1)
  refine ⟨fun i => (2 * Real.pi) ^ i * Z,
    fun i => mul_nonneg (by positivity) (latticeSum_nonneg _), ?_⟩
  unfold SynthesisAt
  intro C CS
  dsimp only [CS, synthesisTable]
  intro F W _ _ _ _ _ _ ell e K₀ B T hell he h
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  let L : F →L[ℝ] W := ell.mkContinuous 1 fun x => (hell x).trans_eq (one_mul _).symm
  have hL : ‖L‖ ≤ 1 := ell.mkContinuous_norm_le zero_le_one _
  have hZ : 0 ≤ Z := latticeSum_nonneg _
  have hpolar : IsOpen (polarDomain (Point D)) :=
    isOpen_Ioi.prod ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have hsmooth := synthesis_smooth L hL K₀ (shell (D + 1)) (Series.isOpen_shell _)
    (fun s i => C s i 0) (fun s => by
      obtain ⟨K', h1, h2, h3⟩ := h.smooth s
      exact ⟨K', h1, h2, h3⟩)
  have hprofile : ∀ k, PrimitiveVector k → ∀ N : ℕ,
      ContDiffOn ℝ ∞ (fun z : (ℝ × Point D) × Point (D + 1) => L (phaseSynthesis (B k z.1) z.2))
        (polarDomain (Point D) ×ˢ univ) ∧
      ∀ j, ∀ z ∈ polarDomain (Point D) ×ˢ (univ : Set (Point (D + 1))),
        ‖iteratedFDeriv ℝ j
          (fun z : (ℝ × Point D) × Point (D + 1) => L (phaseSynthesis (B k z.1) z.2)) z‖
          ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((2 * Real.pi) ^ i * Z) *
              (C (j + (D + 1) + 2) (j - i) N * (‖lattice k‖ ^ N)⁻¹) := by
    intro k hk N
    exact synthesis_smooth L hL (B k) (polarDomain (Point D)) hpolar
      (fun s i => C s i N * (‖lattice k‖ ^ N)⁻¹) fun s => by
        obtain ⟨B', h1, h2⟩ := h.profile s k hk
        exact ⟨B', h1, (h2 N).1, (h2 N).2.1⟩
  refine ⟨fun z => L (phaseSynthesis (K₀ z.1) z.2),
    fun k z => L (phaseSynthesis (B k z.1) z.2), ?_⟩
  constructor
  · exact hsmooth.1
  · intro j z hz
    refine (hsmooth.2 j z hz).trans (Finset.sum_le_sum fun i _ => ?_)
    exact mul_le_mul_of_nonneg_left (le_abs_self _)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) hZ))
  · intro x y z
    change L (phaseSynthesis (K₀ x) (y + lattice z)) = L (phaseSynthesis (K₀ x) y)
    rw [synthesis_periodic (K₀ x) y z]
  · intro k hk
    exact (hprofile k hk 0).1
  · intro k hk j N z hz
    refine ((hprofile k hk N).2 j z hz).trans ?_
    rw [synthesisTable, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_assoc ((j.choose i : ℝ) * _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _)
        (inv_nonneg.2 (pow_nonneg (norm_nonneg _) _)))
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) hZ))
  · intro k z y w
    change L (phaseSynthesis (B k z) (y + lattice w)) = L (phaseSynthesis (B k z) y)
    rw [synthesis_periodic (B k z) y w]
  · intro k hk z hz hr y
    change L (phaseSynthesis (B k z) y) = 0
    rw [h.support k hk z hz hr, synthesis_zero, map_zero]
  · intro x hx y
    let s : ℕ := 0 + (D + 1) + 2
    let w : PhaseMode (D + 1) → ℝ := fun m => phaseWeight 1 (s : ℤ) m
    obtain ⟨K', hK'rep, -, -⟩ := h.smooth s
    choose B' hB'rep hB'cone using fun k : {k : Fin (D + 1) → ℤ // PrimitiveVector k} =>
      h.profile s k.1 k.2
    let c : {k : Fin (D + 1) → ℤ // PrimitiveVector k} → PhaseSeq (D + 1) F := fun k =>
      capCone (direction k.1) (e k.1) (B' k) x
    -- the cones are absolutely summable in the weighted space
    have hcsum : Summable c := by
      let N : ℕ := D + 1 + 2
      have hsum : Summable fun k : {k : Fin (D + 1) → ℤ // PrimitiveVector k} =>
          |C s 0 N| * (2 ^ N * ((1 + ‖lattice k.1‖) ^ N)⁻¹) :=
        (((summable_weight_inv (D + 1)).comp_injective Subtype.val_injective).mul_left
          (2 ^ N)).mul_left _
      refine Summable.of_norm_bounded hsum fun k => ?_
      have h1 : 1 ≤ ‖lattice k.1‖ := by
        have h0 : lattice k.1 ≠ 0 := by
          intro h0
          apply k.2.1
          funext i
          have hi := congrArg (fun v : Point (D + 1) => v i) h0
          simpa [lattice, vec] using hi
        obtain ⟨i, hi⟩ : ∃ i, k.1 i ≠ 0 := Function.ne_iff.1 k.2.1
        have h2 := PiLp.norm_apply_le (lattice k.1) i
        rw [show lattice k.1 i = (k.1 i : ℝ) from rfl, Real.norm_eq_abs] at h2
        refine le_trans ?_ h2
        exact_mod_cast Int.one_le_abs hi
      have hpow : (‖lattice k.1‖ ^ N)⁻¹ ≤ 2 ^ N * ((1 + ‖lattice k.1‖) ^ N)⁻¹ := by
        have h0 : 0 < ‖lattice k.1‖ := zero_lt_one.trans_le h1
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
          mul_comm, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      have hbound : 0 ≤ |C s 0 N| * (‖lattice k.1‖ ^ N)⁻¹ :=
        mul_nonneg (abs_nonneg _) (inv_nonneg.2 (pow_nonneg (norm_nonneg _) _))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow (abs_nonneg _))
      change ‖capCone (direction k.1) (e k.1) (B' k) x‖ ≤ _
      unfold capCone cone
      split_ifs
      swap
      · rwa [norm_zero]
      simp only [sub_zero]
      set v := (e k.1).toContinuousLinearMap.adjoint x with hv
      rcases eq_or_ne v 0 with h0 | h0
      · simpa [h0] using hbound
      have hv1 : ‖v‖ ≤ 1 := by
        refine ((e k.1).toContinuousLinearMap.adjoint.le_opNorm x).trans ?_
        rw [hx, mul_one, ContinuousLinearMap.adjoint.norm_map]
        exact (e k.1).toContinuousLinearMap.opNorm_le_bound zero_le_one fun u => by
          rw [LinearIsometry.coe_toContinuousLinearMap, (e k.1).norm_map, one_mul]
      have hmem : (‖v‖, ‖v‖⁻¹ • v) ∈ polarDomain (Point D) := by
        have hn : ‖‖v‖⁻¹ • v‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
        refine ⟨norm_pos_iff.2 h0, ?_⟩
        change 1 / 2 < ‖‖v‖⁻¹ • v‖ ∧ ‖‖v‖⁻¹ • v‖ < 2
        rw [hn]
        norm_num
      have h3 := (hB'cone k N).2.1 0 _ hmem
      rw [norm_iteratedFDeriv_zero] at h3
      rw [norm_smul, norm_norm]
      refine (mul_le_of_le_one_left (norm_nonneg _) hv1).trans (h3.trans ?_)
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.2 (pow_nonneg (norm_nonneg _) _))
    -- their coefficients are the weighted coefficients of the cones
    have hcrep (k : {k : Fin (D + 1) → ℤ // PrimitiveVector k}) :
        PhaseRep 1 (s : ℤ) ⇑(capCone (direction k.1) (e k.1) (B k.1) x : PhaseSeq (D + 1) F)
          (c k) := by
      intro m
      change capCone (direction k.1) (e k.1) (B' k) x m
        = w m • capCone (direction k.1) (e k.1) (B k.1) x m
      unfold capCone cone
      split_ifs
      · simp only [sub_zero]
        set v := (e k.1).toContinuousLinearMap.adjoint x
        change ‖v‖ • (B' k (‖v‖, ‖v‖⁻¹ • v)) m = w m • ‖v‖ • (B k.1 (‖v‖, ‖v‖⁻¹ • v)) m
        rw [hB'rep k _ m, smul_comm]
      · change (0 : F) = w m • (0 : F)
        rw [smul_zero]
    have hTrep : PhaseRep 1 (s : ℤ) (T x) (K' x + ∑' k, c k) := by
      intro m
      let ev := (lp.evalCLM ℂ (fun _ : PhaseMode (D + 1) => F) 2 m).restrictScalars ℝ
      have h1 : HasSum (fun k => c k m) ((∑' k, c k) m) := hcsum.hasSum.mapL ev
      have h2 : HasSum (fun k : {k : Fin (D + 1) → ℤ // PrimitiveVector k} =>
          w m • capCone (direction k.1) (e k.1) (B k.1) x m) (w m • (T x - K₀ x) m) :=
        ((h.hasSum x hx).mapL ev).const_smul (w m)
      have h3 : (∑' k, c k) m = w m • (T x - K₀ x) m := by
        refine h1.unique (h2.congr_fun fun k => ?_)
        exact hcrep k m
      change K' x m + (∑' k, c k) m = w m • T x m
      rw [h3, hK'rep x m, ← smul_add]
      change w m • (K₀ x m + (T x m - K₀ x m)) = _
      rw [add_sub_cancel]
    have hsum := hcsum.hasSum.mapL (L.comp (synthesisMap (F := F) (d := D + 1) s y))
    have hterm (k : {k : Fin (D + 1) → ℤ // PrimitiveVector k}) :
        capCone (direction k.1) (e k.1) (fun z => L (phaseSynthesis (B k.1 z) y)) x
          = L.comp (synthesisMap s y) (c k) := by
      change _ = L (synthesisMap (0 + (D + 1) + 2) y (c k))
      rw [synthesisMap_apply 0 y (hcrep k)]
      unfold capCone cone
      split_ifs
      · change _ = L (phaseSynthesis (‖_‖ • B k.1 _) y)
        have hsm (r : ℝ) (u : PhaseSeq (D + 1) F) :
            phaseSynthesis (r • u) y = r • phaseSynthesis u y := by
          unfold phaseSynthesis
          rw [← tsum_const_smul'']
          refine tsum_congr fun m => ?_
          change Complex.exp _ • r • u m = r • Complex.exp _ • u m
          rw [smul_comm]
        rw [hsm, map_smul]
      · rw [synthesis_zero, map_zero]
    have hdiff : L (phaseSynthesis (T x) y) - L (phaseSynthesis (K₀ x) y)
        = L.comp (synthesisMap s y) (∑' k, c k) := by
      change _ = L (synthesisMap (0 + (D + 1) + 2) y (∑' k, c k))
      rw [← synthesisMap_apply 0 y hTrep, ← synthesisMap_apply 0 y (hK'rep x), map_add, map_add,
        add_sub_cancel_left]
    change HasSum _ (L (phaseSynthesis (T x) y) - L (phaseSynthesis (K₀ x) y))
    rw [hdiff]
    exact hsum.congr_fun hterm

end BoundaryLayers.Order
