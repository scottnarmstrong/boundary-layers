/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.FastColumns.PoleBlocks
public import BoundaryLayers.Proofs.Regularity.FastColumns.Sylvester
import Mathlib.Analysis.CStarAlgebra.Basic

/-! Lifting the compressed fast graph at a point where the slow tangents vanish. -/

noncomputable section

open ContinuousLinearMap NormedSpace

namespace BoundaryLayers.FastColumns

variable {F U W G : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

@[expose] public def slowKernel (fast : F →L[ℂ] U) : Submodule ℂ U := (adjoint fast).ker

instance (fast : F →L[ℂ] U) : CompleteSpace (slowKernel fast) :=
  (adjoint fast).isClosed_ker.completeSpace_coe

@[expose] public def slowProjection (fast : F →L[ℂ] U)
    (hf : ∀ f, ‖fast f‖ = ‖f‖) : U →L[ℂ] slowKernel fast :=
  (ContinuousLinearMap.id ℂ U - fast.comp (adjoint fast)).codRestrict (slowKernel fast)
    (fun u => by
      change adjoint fast (u - fast (adjoint fast u)) = 0
      rw [map_sub, fast_adjoint_apply hf, sub_self])

public theorem slowProjection_norm (fast : F →L[ℂ] U)
    (hf : ∀ f, ‖fast f‖ = ‖f‖) : ‖slowProjection fast hf‖ ≤ 2 := by
  have hfast : ‖fast‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun f => by rw [hf, one_mul]
  have hadj : ‖adjoint fast‖ ≤ 1 := by simpa using hfast
  apply opNorm_le_bound _ (by norm_num)
  intro u
  change ‖u - fast (adjoint fast u)‖ ≤ 2 * ‖u‖
  calc
    _ ≤ ‖u‖ + ‖adjoint fast u‖ := by simpa only [hf] using norm_sub_le u (fast (adjoint fast u))
    _ ≤ ‖u‖ + 1 * ‖u‖ := add_le_add_right (le_of_opNorm_le _ hadj _) _
    _ = _ := by ring

@[expose] public def slowPhase (fast : F →L[ℂ] U) (phase : U →L[ℂ] U)
    (hp : ∀ u, adjoint fast u = 0 → adjoint fast (phase u) = 0) :
    slowKernel fast →L[ℂ] slowKernel fast :=
  (phase.comp (slowKernel fast).subtypeL).codRestrict (slowKernel fast)
    (fun u => hp u u.property)

public theorem norm_exp_of_skew {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (A : Y →L[ℂ] Y) (hA : ∀ u v, inner ℂ (A u) v = -inner ℂ u (A v))
    (t : ℝ) : ‖exp ((-t : ℂ) • A)‖ ≤ 1 := by
  cases subsingleton_or_nontrivial Y with
  | inl h =>
    let := h
    rw [Subsingleton.elim (exp ((-t : ℂ) • A)) 0, norm_zero]
    exact zero_le_one
  | inr h =>
    let := h
    have hadj : adjoint A = -A := by
      apply ContinuousLinearMap.ext
      intro u
      apply ext_inner_right ℂ
      intro v
      rw [adjoint_inner_left, neg_apply, inner_neg_left, hA, neg_neg]
    let : NormedAlgebra ℚ (Y →L[ℂ] Y) := NormedAlgebra.restrictScalars ℚ ℂ _
    apply (CStarRing.norm_of_mem_unitary (exp_mem_unitary_of_mem_skewAdjoint (x := (-t : ℂ) • A) ?_)).le
    rw [skewAdjoint.mem_iff, star_smul, star_eq_adjoint, hadj]
    simp

omit [CompleteSpace W] [CompleteSpace G] in
public theorem slowPhase_skew {fast : F →L[ℂ] U} {o : LayerOps U W G} {K : ℝ}
    (h : o.IsLayer K) (hp : ∀ u, adjoint fast u = 0 → adjoint fast (o.phase u) = 0)
    (u v : slowKernel fast) :
    inner ℂ (slowPhase fast o.phase hp u) v = -inner ℂ u (slowPhase fast o.phase hp v) :=
  h.skew u v

public theorem lift_forward_graph {fast : F →L[ℂ] U} {o : LayerOps U W G} {K : ℝ}
    (hl : o.IsLayer K) (hf : ∀ f, ‖fast f‖ = ‖f‖)
    (ht : ∀ u, adjoint fast u = 0 → o.tangent u = 0)
    (hp : ∀ u, adjoint fast u = 0 → adjoint fast (o.phase u) = 0)
    (X : F →L[ℂ] F) (hX : GraphInvariant (compress fast o).generator X)
    {C d : ℝ} (hC : 0 ≤ C) (hd : 0 < d)
    (hB : ∀ t : ℝ, 0 ≤ t →
      ‖exp ((t : ℂ) • graphGenerator (compress fast o).generator X)‖ ≤ C * Real.exp (-d * t)) :
    ∃ P : F →L[ℂ] slowKernel fast,
      ‖P‖ ≤ (C / d) * (2 * ‖o.generator‖ * max 1 ‖X‖) ∧
      ∀ f, o.generator (fast f + P f, fast (X f)) =
        let g := graphGenerator (compress fast o).generator X f
        (fast g + P g, fast (X g)) := by
  let B := graphGenerator (compress fast o).generator X
  let A := slowPhase fast o.phase hp
  let j := fast.prod (fast.comp X)
  let H := (slowProjection fast hf).comp ((fst ℂ U U).comp (o.generator.comp j))
  obtain ⟨P, he, hP⟩ := sylvester_solve A B zero_le_one hC hd
    (fun t _ => norm_exp_of_skew A (slowPhase_skew hl hp) t) hB (-H)
  have hH : ‖H‖ ≤ 2 * ‖o.generator‖ * max 1 ‖X‖ := by
    apply opNorm_le_bound _ (by positivity)
    intro f
    have hj : ‖j f‖ ≤ max 1 ‖X‖ * ‖f‖ := by
      change max ‖fast f‖ ‖fast (X f)‖ ≤ _
      rw [hf, hf, max_le_iff]
      exact ⟨(one_mul ‖f‖).symm.le.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
        (X.le_opNorm f).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
    change ‖slowProjection fast hf (o.generator (j f)).1‖ ≤ _
    calc
      _ ≤ 2 * ‖(o.generator (j f)).1‖ :=
        le_of_opNorm_le _ (slowProjection_norm fast hf) _
      _ ≤ 2 * (‖o.generator‖ * ‖j f‖) := by
        gcongr
        exact (norm_fst_le _).trans (o.generator.le_opNorm _)
      _ ≤ 2 * (‖o.generator‖ * (max 1 ‖X‖ * ‖f‖)) := by gcongr
      _ = _ := by ring
  refine ⟨P, ?_, ?_⟩
  · rw [one_mul, norm_neg] at hP
    exact hP.trans (mul_le_mul_of_nonneg_left hH (div_nonneg hC hd.le))
  · intro f
    have heq : A (P f) - P (B f) = -H f :=
      congrArg (fun T : F →L[ℂ] slowKernel fast => T f) he
    have hf₁ : adjoint fast (o.generator (j f)).1 = B f :=
      congrArg Prod.fst (compress_generator (o := o) (fast := fast) f (X f)).symm
    have hf₂ : adjoint fast (o.generator (j f)).2 = X (B f) :=
      (congrArg Prod.snd (compress_generator (o := o) (fast := fast) f (X f)).symm).trans (hX f)
    have hslow (v : slowKernel fast) : inner ℂ (v : U) (o.generator (j f)).2 = 0 := by
      rw [slow_flux_generator (ht v v.property)]
      change inner ℂ (v : U) (o.phase (fast (X f))) = 0
      calc
        _ = -inner ℂ (o.phase v) (fast (X f)) := by rw [hl.skew, neg_neg]
        _ = 0 := by rw [← adjoint_inner_left, hp v v.property, inner_zero_left, neg_zero]
    have hh : (o.generator (j f)).2 = fast (X (B f)) := by
      let v := slowProjection fast hf (o.generator (j f)).2
      have hzero : inner ℂ (v : U) (fast (X (B f))) = 0 := by
        rw [← adjoint_inner_left]
        rw [show adjoint fast (v : U) = 0 from v.property, inner_zero_left]
      have hz : (v : U) = 0 := by
        apply (inner_self_eq_zero (𝕜 := ℂ)).mp
        change inner ℂ (v : U)
          ((o.generator (j f)).2 - fast (adjoint fast (o.generator (j f)).2)) = 0
        rw [inner_sub_right, hf₂, hslow v, hzero, sub_zero]
      change (o.generator (j f)).2 - fast (adjoint fast (o.generator (j f)).2) = 0 at hz
      rw [hf₂] at hz
      exact sub_eq_zero.mp hz
    have hsum : (fast f + (P f : U), fast (X f)) = j f + ((P f : U), 0) := by
      simp [j]
    rw [hsum, map_add, generator_slow_potential (ht _ (P f).property)]
    apply Prod.ext
    · change (o.generator (j f)).1 + o.phase (P f) = fast (B f) + (P (B f) : U)
      have hforce : o.phase (P f) - (P (B f) : U) =
          -((o.generator (j f)).1 - fast (B f)) := by
        have hc := congrArg (fun w : slowKernel fast => (w : U)) heq
        change o.phase (P f) - (P (B f) : U) =
          -((o.generator (j f)).1 - fast (adjoint fast (o.generator (j f)).1)) at hc
        simpa only [hf₁] using hc
      calc
        _ = (o.generator (j f)).1 + (o.phase (P f) - (P (B f) : U)) + (P (B f) : U) := by abel
        _ = _ := by rw [hforce]; abel
    · change (o.generator (j f)).2 + 0 = fast (X (B f))
      rw [add_zero, hh]

end BoundaryLayers.FastColumns
