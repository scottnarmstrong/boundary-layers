/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Expansion.JetCalculus.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-! `JetBound` for a composition `u ∘ ψ`, when the derivatives of `ψ` in the directions of `L'` point in the
directions of `L`. Expansion paper, Section 4.1. -/

public section

open Set Filter
open scoped BigOperators ContDiff Topology Nat

noncomputable section

namespace BoundaryLayers

variable {V W E E' F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- There are at most `n!` ordered partitions of `Fin n`. -/
private theorem card_orderedFinpartition_le (n : ℕ) : Fintype.card (OrderedFinpartition n) ≤ n ! := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Fintype.card_congr (OrderedFinpartition.extendEquiv n), Fintype.card_sigma, Nat.factorial_succ]
    calc ∑ c : OrderedFinpartition n, Fintype.card (Option (Fin c.length))
        ≤ ∑ _c : OrderedFinpartition n, (n + 1) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [Fintype.card_option, Fintype.card_fin]
          exact Nat.succ_le_succ c.length_le
      _ = Fintype.card (OrderedFinpartition n) * (n + 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ (n + 1) * n ! := by
          rw [mul_comm]
          exact Nat.mul_le_mul_left _ ih

namespace JetBound

variable {L : V →L[ℝ] E} {L' : W →L[ℝ] E'} {r : ℕ} {S : Set E} {S' : Set E'} {B : E → ℝ} {u : E → F}
  {ψ : E' → E} {D : ℝ}

/-- Composition with a smooth map `ψ` from `S'` to `S`. Each derivative of `ψ` of order `1 ≤ i ≤ r`, taken in the
directions of `L'`, has to be `L` applied to a multilinear map of norm at most `D ^ i`. -/
theorem comp_smooth (h : JetBound L r S B u) (su : SmoothNear S u) (sψ : SmoothNear S' ψ) (hψ : MapsTo ψ S' S)
    (hD : 1 ≤ D)
    (hM : ∀ i, 1 ≤ i → i ≤ r → ∀ z ∈ S', ∃ M : ContinuousMultilinearMap ℝ (fun _ : Fin i => W) V,
      ((iteratedFDeriv ℝ i ψ z).compContinuousLinearMap fun _ => L') = L.compContinuousMultilinearMap M ∧
        ‖M‖ ≤ D ^ i) :
    JetBound L' r S' (fun z => r ! * D ^ r * B (ψ z)) (fun z => u (ψ z)) := by
  intro i hi z hz
  have hB : 0 ≤ B (ψ z) := h.nonneg (hψ hz)
  have e := iteratedFDeriv_comp (𝕜 := ℝ) (g := u) (f := ψ) (x := z) (n := (i : ℕ∞ω))
    ((su.contDiffAt_infty (hψ hz)).of_le (by exact_mod_cast le_top))
    ((sψ.contDiffAt_infty hz).of_le (by exact_mod_cast le_top)) le_rfl
  have hterm : ∀ c : OrderedFinpartition i,
      ‖((ftaylorSeries ℝ u (ψ z)).compAlongOrderedFinpartition
          (ftaylorSeries ℝ ψ z) c).compContinuousLinearMap fun _ => L'‖ ≤ B (ψ z) * D ^ i := by
    intro c
    have hex : ∀ m : Fin c.length, ∃ M : ContinuousMultilinearMap ℝ (fun _ : Fin (c.partSize m) => W) V,
        ((iteratedFDeriv ℝ (c.partSize m) ψ z).compContinuousLinearMap fun _ => L') =
          L.compContinuousMultilinearMap M ∧ ‖M‖ ≤ D ^ c.partSize m :=
      fun m => hM _ (c.partSize_pos m) ((c.partSize_le m).trans hi) z hz
    choose M hM1 hM2 using hex
    have e2 : (((ftaylorSeries ℝ u (ψ z)).compAlongOrderedFinpartition
          (ftaylorSeries ℝ ψ z) c).compContinuousLinearMap fun _ => L') =
        c.compAlongOrderedFinpartition
          ((iteratedFDeriv ℝ c.length u (ψ z)).compContinuousLinearMap fun _ => L) M := by
      ext v
      change iteratedFDeriv ℝ c.length u (ψ z)
          (fun m => iteratedFDeriv ℝ (c.partSize m) ψ z fun k => L' (v (c.emb m k))) =
        iteratedFDeriv ℝ c.length u (ψ z) (fun m => L (M m fun k => v (c.emb m k)))
      congr 1
      funext m
      exact DFunLike.congr_fun (hM1 m) (fun k => v (c.emb m k))
    rw [e2]
    refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
    have hsum : ∑ m, c.partSize m = i := by
      simpa using Fintype.card_congr c.equivSigma
    refine mul_le_mul (h _ (c.length_le.trans hi) _ (hψ hz)) ?_ (by positivity) hB
    calc ∏ m, ‖M m‖ ≤ ∏ m, D ^ c.partSize m :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun m _ => hM2 m
      _ = D ^ i := by rw [Finset.prod_pow_eq_pow_sum, hsum]
  have e3 : ((iteratedFDeriv ℝ i (fun z => u (ψ z)) z).compContinuousLinearMap fun _ => L') =
      ∑ c : OrderedFinpartition i, ((ftaylorSeries ℝ u (ψ z)).compAlongOrderedFinpartition
        (ftaylorSeries ℝ ψ z) c).compContinuousLinearMap fun _ => L' := by
    rw [show (fun z => u (ψ z)) = u ∘ ψ from rfl, e]
    ext v
    simp [FormalMultilinearSeries.taylorComp]
  rw [e3]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => hterm c).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : (Fintype.card (OrderedFinpartition i) : ℝ) ≤ r ! := by
    exact_mod_cast (card_orderedFinpartition_le i).trans (Nat.factorial_le hi)
  calc (Fintype.card (OrderedFinpartition i) : ℝ) * (B (ψ z) * D ^ i) ≤ r ! * (B (ψ z) * D ^ r) := by
        have : D ^ i ≤ D ^ r := pow_le_pow_right₀ hD hi
        gcongr
    _ = r ! * D ^ r * B (ψ z) := by ring

/-- Composition when `u` is bounded in all directions: the derivatives of `ψ` in the directions of `L'` are at most
`D ^ i`. -/
theorem comp_smooth_id (h : JetBound (ContinuousLinearMap.id ℝ E) r S B u) (su : SmoothNear S u)
    (sψ : SmoothNear S' ψ) (hψ : MapsTo ψ S' S) (hD : 1 ≤ D)
    (hM : ∀ i, 1 ≤ i → i ≤ r → ∀ z ∈ S', ‖(iteratedFDeriv ℝ i ψ z).compContinuousLinearMap fun _ => L'‖ ≤ D ^ i) :
    JetBound L' r S' (fun z => r ! * D ^ r * B (ψ z)) (fun z => u (ψ z)) :=
  h.comp_smooth su sψ hψ hD fun i h1 h2 z hz =>
    ⟨(iteratedFDeriv ℝ i ψ z).compContinuousLinearMap fun _ => L', by ext; rfl, hM i h1 h2 z hz⟩

/-- Composition when the directions of `u` are measured by `s • id` with `s > 0`: the derivatives of `ψ` in the
directions of `L'` are at most `s * D ^ i`. -/
theorem comp_smooth_smul {s : ℝ} (hs : 0 < s) (h : JetBound (s • ContinuousLinearMap.id ℝ E) r S B u)
    (su : SmoothNear S u) (sψ : SmoothNear S' ψ) (hψ : MapsTo ψ S' S) (hD : 1 ≤ D)
    (hM : ∀ i, 1 ≤ i → i ≤ r → ∀ z ∈ S',
      ‖(iteratedFDeriv ℝ i ψ z).compContinuousLinearMap fun _ => L'‖ ≤ s * D ^ i) :
    JetBound L' r S' (fun z => r ! * D ^ r * B (ψ z)) (fun z => u (ψ z)) := by
  refine h.comp_smooth su sψ hψ hD fun i h1 h2 z hz =>
    ⟨s⁻¹ • (iteratedFDeriv ℝ i ψ z).compContinuousLinearMap fun _ => L', ?_, ?_⟩
  · ext v
    simp [smul_inv_smul₀ hs.ne']
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), inv_mul_le_iff₀ hs]
    exact hM i h1 h2 z hz

end JetBound

end BoundaryLayers
