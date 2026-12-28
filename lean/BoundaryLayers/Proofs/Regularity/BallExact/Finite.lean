/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.BallExact.Arrays
import all BoundaryLayers.Proofs.Regularity.Graphs.Energy
import BoundaryLayers.Proofs.Regularity.Layer.Energy
import BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The finite layer. -/

open MeasureTheory Set Filter NormedSpace
open scoped ENNReal ContDiff Topology

noncomputable section

namespace BoundaryLayers.BallExact

variable {d m : ℕ}
variable (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
variable (R : ℕ) (n : Point d)

public abbrev finiteOps := ballOps L R (activeModes R n) n

private theorem layer_properties {ell : ℝ} (hell : 0 < ell)
    (hL : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re) (hn : ‖n‖ = 1) :
    ∃ K ≥ 2, (finiteOps L R n).IsLayer K ∧ (finiteOps L R n).Active K := by
  classical
  let S := activeModes R n
  let B := modeBall d R
  let o := finiteOps L R n
  let K := 2 + (‖o.phase‖ + ‖o.tangent‖ + ‖L‖ + ell⁻¹ + ∑ k : S, (phaseP n k.1)⁻¹)
  have hp (k : S) : 0 < phaseP n k.1 := norm_pos_iff.mpr (Finset.mem_filter.mp k.2).2
  have hS : S ⊆ B := active_subset R n
  have hsum : 0 ≤ ∑ k : S, (phaseP n k.1)⁻¹ := Finset.sum_nonneg fun k _ => (inv_pos.mpr (hp k)).le
  have hnonneg := inv_nonneg.mpr hell.le
  have hK : 2 ≤ K := by
    dsimp only [K]
    linarith [norm_nonneg o.phase, norm_nonneg o.tangent, norm_nonneg L]
  have hKpos : 0 < K := by linarith
  refine ⟨K, hK, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro w
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [finiteOps, ballOps, diag_at, normalMap]
    change (∑ k : B, ‖phaseNormal n (w k)‖ ^ 2) = ∑ k : B, ‖w k‖ ^ 2
    simp only [normal_norm, hn, one_mul]
  · intro u
    have hh : arrayExtend B _ (o.embed u) = arrayExtend S _ u := by
      apply Subtype.ext
      funext k
      by_cases hk : k ∈ B
      · rw [extend_at (o.embed u) (⟨k, hk⟩ : B)]
        exact restrict_at _ ⟨k, hk⟩
      · rw [extend_off _ hk, extend_off _ (fun hs => hk (hS hs))]
    simpa only [extend_norm] using congrArg norm hh
  · intro w u
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k.1 ∈ S
    · let j : S := ⟨k.1, hk⟩
      have hj := tangent_at (n := n) L hS u j
      change o.tangent u k = _ at hj
      rw [hj]
      change inner ℂ (phaseNormal n (w k)) (Complex.I • phaseNormal (project n (phaseFreq k.1)) (u j)) = 0
      rw [inner_smul_right, normal_inner, projection_orthogonal n _ hn, Complex.ofReal_zero, zero_mul, mul_zero]
    · rw [tangent_off (n := n) L u k hk, inner_zero_right]
  · intro u v
    rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    change inner ℂ ((Complex.I * (phaseA n k.1 : ℂ)) • u k) (v k) =
      -inner ℂ (u k) ((Complex.I * (phaseA n k.1 : ℂ)) • v k)
    simp [inner_smul_left, inner_smul_right, mul_assoc]
  · change ‖o.phase‖ ≤ K
    dsimp only [K]
    linarith [norm_nonneg o.tangent, norm_nonneg L]
  · change ‖o.tangent‖ ≤ K
    dsimp only [K]
    linarith [norm_nonneg o.phase, norm_nonneg L]
  · have hLk : ‖L‖ ≤ K := by
      dsimp only [K]
      linarith [norm_nonneg o.phase, norm_nonneg o.tangent]
    refine (ContinuousLinearMap.opNorm_le_bound (M := ‖L‖) _ (norm_nonneg L) ?_).trans hLk
    intro g
    change ‖arrayRestrict B _ (L (arrayExtend B _ g))‖ ≤ _
    exact (restrict_norm_le _).trans ((L.le_opNorm _).trans_eq (by rw [extend_norm]))
  · intro g
    change K⁻¹ * ‖g‖ ^ 2 ≤ (inner ℂ g (arrayRestrict B _ (L (arrayExtend B _ g)))).re
    rw [arrayRestrict, ContinuousLinearMap.adjoint_inner_right]
    have h := hL (arrayExtend B _ g)
    rw [extend_norm] at h
    exact (mul_le_mul_of_nonneg_right ((inv_le_comm₀ hKpos hell).mpr (by
        dsimp only [K]; linarith [norm_nonneg o.phase, norm_nonneg o.tangent, norm_nonneg L]))
      (sq_nonneg _)).trans h
  · intro u
    have hbound (k : S) : K⁻¹ ≤ phaseP n k.1 := by
      apply (inv_le_comm₀ hKpos (hp k)).mpr
      calc
        _ ≤ ∑ j : S, (phaseP n j.1)⁻¹ :=
          Finset.single_le_sum (fun j _ => (inv_pos.mpr (hp j)).le) (Finset.mem_univ k)
        _ ≤ K := by dsimp only [K]; linarith [norm_nonneg o.phase, norm_nonneg o.tangent, norm_nonneg L]
    have he : arrayExtend B _ (o.tangent u) =
        arrayExtend S _ (arrayDiag S (fun k => tangentialMap n k) u) := by
      apply Subtype.ext
      funext k
      by_cases hk : k ∈ B
      · rw [extend_at (o.tangent u) (⟨k, hk⟩ : B)]
        exact restrict_at _ ⟨k, hk⟩
      · rw [extend_off _ hk, extend_off _ (fun hs => hk (hS hs))]
    have he' := congrArg norm he
    simp only [extend_norm] at he'
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _)
    rw [he', mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [diag_at]
    change K⁻¹ ^ 2 * ‖u k‖ ^ 2 ≤ ‖Complex.I • phaseNormal (project n (phaseFreq k.1)) (u k)‖ ^ 2
    rw [norm_smul, Complex.norm_I, one_mul, normal_norm, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr hKpos.le) (hbound k) 2) (sq_nonneg _)

public theorem normal_flux {ell : ℝ} (hell : 0 < ell)
    (hL : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re) (hn : ‖n‖ = 1)
    (z : VB (activeModes R n) m × VB (activeModes R n) m) :
    (finiteOps L R n).normal.adjoint ((finiteOps L R n).flux z) =
      (finiteOps L R n).embed z.2 := by
  obtain ⟨K, hK, ho, _⟩ := layer_properties L R n hell hL hn
  exact (RegLayerIdentity.proof _ _ _ _ K hK ho z).1

public theorem graph_data {ell : ℝ} (hell : 0 < ell)
    (hL : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re) (hn : ‖n‖ = 1) :
    let M := (finiteOps L R n).generator
    let X := forwardGraph M
    GraphInvariant M X ∧ X.IsInvertible ∧
      ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
        ‖exp ((t : ℂ) • graphGenerator M X)‖ ≤ C * Real.exp (-(t / C)) := by
  dsimp only
  let U := VB (activeModes R n) m
  let M := (finiteOps L R n).generator
  obtain ⟨K, hK, ho, ha⟩ := layer_properties L R n hell hL hn
  obtain ⟨j, hj, hd⟩ := RegLayerDissipative.proof
  have hKj : 2 ≤ K ^ j := hK.trans ((le_self_pow₀ (by linarith) (by omega)) :
    K ≤ K ^ j)
  have hD : GraphDissipative (K ^ j)⁻¹ (K ^ j) M := hd U _ _ _ K hK ho ha
  obtain ⟨c, hsplit⟩ := RegGraphSplit.proof
  obtain ⟨X, X', Y, Y', Z, hX, _, hInv, _, _, _, _, _, hPos, hExp⟩ :=
    hsplit U (K ^ j) M hKj hD
  have hex : ∃ X₀ : U →L[ℂ] U, GraphInvariant M X₀ ∧ ∀ u, 0 ≤ (inner ℂ u (X₀ u)).re :=
    ⟨X, hX, fun u => (by positivity : 0 ≤ ((K ^ j) ^ c)⁻¹ * ‖u‖ ^ 2).trans (hPos u).1⟩
  have hchoice : GraphInvariant M (forwardGraph M) ∧ ∀ u, 0 ≤ (inner ℂ u (forwardGraph M u)).re := by
    rw [forwardGraph, dite_eq_left hex]
    exact hex.choose_spec
  -- Uniqueness of the accretive invariant graph follows by testing the decaying flow.
  have hEq : forwardGraph M = X := by
    ext u : 1
    let g := graphGenerator M X
    let f : ℝ → U := fun t => exp ((t : ℂ) • g) u
    let z : ℝ → U × U := fun t => (f t, X (f t))
    have hdz t : HasDerivAt z (M (z t)) t := by
      have hf : HasDerivAt f (g (f t)) t := Graphs.derivFlow g t u
      have hg := hf.prodMk ((X.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf)
      change HasDerivAt z ((M (z t)).1, X (M (z t)).1) t at hg
      rwa [← hX (f t)] at hg
    have hf0 : Tendsto f atTop (𝓝 0) := by
      apply squeeze_zero_norm' (a := fun t => ((K ^ j) ^ c * Real.exp (-(t / (K ^ j) ^ c))) * ‖u‖)
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hExp t ht).1 (norm_nonneg _))
      · have hlim := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_id.atTop_div_const (by positivity : 0 < (K ^ j) ^ c)))
        simpa only [Function.comp_def, id_eq, mul_zero, zero_mul] using hlim.const_mul ((K ^ j) ^ c) |>.mul_const ‖u‖
    have hz := hf0.prodMk_nhds ((X.continuous.tendsto 0).comp hf0)
    have h := RegGraphUnique.proof U (K ^ j) M (forwardGraph M) hKj hD
      hchoice.1 hchoice.2 z ((continuous_iff_continuousAt.mpr fun t => (hdz t).continuousAt).continuousOn)
      (fun t _ => hdz t) (by simpa only [z, map_zero, Prod.zero_eq_mk, Function.comp_def] using hz) 0 le_rfl
    simpa [z, f] using h.symm
  rw [hEq]
  refine ⟨hX, ⟨⟨(⟨X.toLinearMap, X'.toLinearMap, fun u => (hInv u).1,
    fun u => (hInv u).2.1⟩ : U ≃ₗ[ℂ] U), X.continuous, X'.continuous⟩, rfl⟩, ?_⟩
  exact ⟨(K ^ j) ^ c, by positivity, fun t ht => (hExp t ht).1⟩

public theorem forward_trajectory {ell : ℝ} (hell : 0 < ell)
    (hL : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re) (hn : ‖n‖ = 1)
    (u₀ : VB (activeModes R n) m) :
    let M := (finiteOps L R n).generator
    ∃ z : ℝ → VB (activeModes R n) m × VB (activeModes R n) m,
      z 0 = (u₀, forwardGraph M u₀) ∧ ContDiff ℝ ∞ z ∧
      (∀ t, HasDerivAt z (M (z t)) t) ∧ MemLp z 2 depthMeasure := by
  let U := VB (activeModes R n) m
  let M := (finiteOps L R n).generator
  let X := forwardGraph M
  obtain ⟨hX, _, C, hC, hExp⟩ := graph_data L R n hell hL hn
  let g := graphGenerator M X
  let f : ℝ → U := fun t => exp ((t : ℂ) • g) u₀
  let J : U →L[ℂ] U × U := (ContinuousLinearMap.id ℂ U).prod X
  let z : ℝ → U × U := fun t => J (f t)
  have hdf t : HasDerivAt f (g (f t)) t := Graphs.derivFlow g t u₀
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hdf t).continuousAt
  have hfs : ContDiff ℝ ∞ f := by
    apply contDiff_infty.mpr
    intro j
    induction j with
    | zero => exact contDiff_zero.mpr hfc
    | succ j ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun t => (hdf t).differentiableAt, by simp, ?_⟩
      have heq : deriv f = fun t => g (f t) := funext fun t => (hdf t).deriv
      rw [heq]
      exact (g.restrictScalars ℝ).contDiff.comp ih
  have hz0 : z 0 = (u₀, X u₀) := by simp [z, f, J]
  refine ⟨z, hz0, (J.restrictScalars ℝ).contDiff.comp hfs, ?_, ?_⟩
  · intro t
    have hd := (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hdf t)
    change HasDerivAt z ((M (z t)).1, X (M (z t)).1) t at hd
    have he : (M (z t)).2 = X (M (z t)).1 := hX (f t)
    rw [← he, Prod.mk.eta] at hd
    exact hd
  · apply J.comp_memLp'
    have hfL : MemLp f 2 depthMeasure := by
      apply (integrable_norm_rpow_iff hfc.aestronglyMeasurable (by norm_num) (by norm_num)).1
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      have hi := (integrableOn_exp_mul_Ioi (a := -2 / C) (div_neg_of_neg_of_pos (by norm_num) hC) 0).const_mul
        ((C * ‖u₀‖) ^ 2)
      apply hi.mono' (hfc.norm.pow 2).aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      change ‖‖f t‖ ^ 2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hb := (ContinuousLinearMap.le_opNorm (exp ((t : ℂ) • g)) u₀).trans
        (mul_le_mul_of_nonneg_right (hExp t ht.le) (norm_nonneg _))
      calc
        ‖f t‖ ^ 2 ≤ (C * Real.exp (-(t / C)) * ‖u₀‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb 2
        _ = (C * ‖u₀‖) ^ 2 * Real.exp (-2 / C * t) := by
          rw [mul_right_comm, mul_pow, ← Real.exp_nat_mul]
          congr 2
          ring
    exact hfL

end BoundaryLayers.BallExact
