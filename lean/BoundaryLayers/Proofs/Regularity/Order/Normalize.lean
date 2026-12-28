/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Order.Interfaces
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Normalization of a fixed input. -/

open Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.Order

variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem modeSobolev_smul (s : ℤ) (u : PhaseSeq d F) (a : ℝ) (hu : ModeSobolev s u) :
    ModeSobolev s (a • u : PhaseSeq d F) := by
  unfold ModeSobolev at hu ⊢
  refine (hu.mul_left (‖a‖ ^ 2)).congr fun k => ?_
  rw [lp.coeFn_smul, Pi.smul_apply, norm_smul]
  ring

theorem phaseNorm_smul {s : ℤ} {u : PhaseSeq d F} (a : ℝ) :
    phaseNorm s (a • u : PhaseSeq d F) = ‖a‖ * phaseNorm s u := by
  unfold phaseNorm
  simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul]
  have h (k : PhaseMode d) : (phaseWeight 1 s k * (‖a‖ * ‖u k‖)) ^ 2 =
      ‖a‖ ^ 2 * (phaseWeight 1 s k * ‖u k‖) ^ 2 := by ring
  simp only [h, tsum_mul_left, Real.sqrt_mul (sq_nonneg ‖a‖), Real.sqrt_sq (norm_nonneg _)]

theorem sphereSeries_smul {D : ℕ} {C : ℕ → ℕ → ℕ → ℝ}
    {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)}
    {K : Point (D + 1) → PhaseSeq (D + 1) F}
    {B : (Fin (D + 1) → ℤ) → ℝ × Point D → PhaseSeq (D + 1) F}
    {T : Point (D + 1) → PhaseSeq (D + 1) F}
    (h : SphereSeries C e K B T) (a : ℝ) :
    SphereSeries (fun s j N => ‖a‖ * C s j N) e (fun x => a • K x)
      (fun k z => a • B k z) (fun x => a • T x) := by
  have hshell : IsOpen (shell (D + 1)) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hpolar : IsOpen (polarDomain (Point D)) := isOpen_Ioi.prod
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  have hder {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → PhaseSeq (D + 1) F) (S : Set E) (hS : IsOpen S)
      (hf : ContDiffOn ℝ ∞ f S) (j : ℕ) (x : E) (hx : x ∈ S) :
      ‖iteratedFDeriv ℝ j (fun y => a • f y) x‖ = ‖a‖ * ‖iteratedFDeriv ℝ j f x‖ := by
    rw [iteratedFDeriv_const_smul_apply' ((hf.contDiffAt (hS.mem_nhds hx)).of_le
      (by exact_mod_cast le_top)), norm_smul]
  have hrep (s : ℕ) (u v : PhaseSeq (D + 1) F) (hv : PhaseRep 1 s u v) :
      PhaseRep 1 s (a • u : PhaseSeq (D + 1) F) (a • v) := by
    intro k
    simp only [lp.coeFn_smul, Pi.smul_apply, hv k, smul_comm a (phaseWeight 1 s k)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    obtain ⟨K', hr, hs, hb⟩ := h.smooth s
    refine ⟨fun x => a • K' x, fun x => hrep s _ _ (hr x), hs.const_smul _, ?_⟩
    intro j x hx
    rw [hder _ _ hshell hs j x hx]
    exact mul_le_mul_of_nonneg_left (hb j x hx) (norm_nonneg _)
  · intro s k hk
    obtain ⟨B', hr, hb⟩ := h.profile s k hk
    refine ⟨fun z => a • B' z, fun z => hrep s _ _ (hr z), fun N => ?_⟩
    exact ⟨(hb N).1.const_smul _, fun j z hz => by
      dsimp only
      rw [hder _ _ hpolar (hb N).1 j z hz, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hb N).2.1 j z hz) (norm_nonneg _),
      fun z hz h => by simp only [(hb N).2.2 z hz h, smul_zero]⟩
  · intro k hk z hz hr
    rw [h.support k hk z hz hr, smul_zero]
  · intro x hx
    have hh := (h.hasSum x hx).const_smul a
    rw [smul_sub] at hh
    refine hh.congr_fun fun k => ?_
    unfold capCone cone
    split
    · rw [smul_comm]
    · rw [smul_zero]

end BoundaryLayers.Order
