/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.FastColumns.Frame
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! The inverse Sylvester bound in the pole quotient. -/

noncomputable section

open ContinuousLinearMap NormedSpace

namespace BoundaryLayers.FastColumns

variable {F U W G : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

local instance inverseNorm (fast : F →L[ℂ] U) :
    Norm ((F →L[ℂ] (slowKernel fast × F × slowKernel fast)) →L[ℂ]
      (F →L[ℂ] (slowKernel fast × F × slowKernel fast))) := by
  let Z := F →L[ℂ] (slowKernel fast × F × slowKernel fast)
  let z1 : SeminormedAddCommGroup Z := inferInstance
  let z2 : NormedSpace ℂ Z := inferInstance
  exact @hasOpNorm ℂ ℂ Z Z z1 z1 inferInstance inferInstance z2 z2 (RingHom.id ℂ)

private theorem quotient_sylvester_inverse {fast : F →L[ℂ] U} {o : LayerOps U W G} {K R : ℝ}
    (hl : o.IsLayer K) (hf : ∀ f, ‖fast f‖ = ‖f‖)
    (ht : ∀ u, adjoint fast u = 0 → o.tangent u = 0)
    (hp : ∀ u, adjoint fast u = 0 → adjoint fast (o.phase u) = 0)
    (hpf : ∀ f, fast (adjoint fast (o.phase (fast f))) = o.phase (fast f))
    {X Y J : F →L[ℂ] F} (hJ : ∀ f, J ((Y - X) f) = f)
    (P : F →L[ℂ] slowKernel fast) (hX : GraphInvariant (compress fast o).generator X)
    (hY : GraphInvariant (compress fast o).generator Y)
    (hR : 2 ≤ R)
    (hT : ‖(quotient fast hf X J P).comp (o.generator.comp (complement fast (Y - X)))‖ ≤ R)
    (hYb : ∀ t : ℝ, 0 ≤ t →
      ‖exp ((-t : ℂ) • graphGenerator (compress fast o).generator Y)‖ ≤ R)
    (B : F →L[ℂ] F) {D d : ℝ} (hD : 0 ≤ D) (hd : 0 < d)
    (hB : ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • B)‖ ≤ D * Real.exp (-d * t))
    {L : ℝ} (hL : R ≤ L) (hLD : R * D / d ≤ L) :
    let T := (quotient fast hf X J P).comp (o.generator.comp (complement fast (Y - X)))
    ∃ V : (F →L[ℂ] (slowKernel fast × F × slowKernel fast)) →L[ℂ] (F →L[ℂ] (slowKernel fast × F × slowKernel fast)),
        ‖V‖ ≤ L ^ 8 ∧
      (∀ H, sylvester T B (V H) = H) ∧ ∀ H, V (sylvester T B H) = H := by
  let S := slowKernel fast
  let T := (quotient fast hf X J P).comp (o.generator.comp (complement fast (Y - X)))
  let A := slowPhase fast o.phase hp
  let B' := graphGenerator (compress fast o).generator Y
  let C₁₂ := ((fst ℂ S (F × S)).comp T).comp ((inr ℂ S (F × S)).comp (inl ℂ F S))
  let C₁₃ := ((fst ℂ S (F × S)).comp T).comp ((inr ℂ S (F × S)).comp (inr ℂ F S))
  let C₂₃ := ((fst ℂ F S).comp ((snd ℂ S (F × S)).comp T)).comp
    ((inr ℂ S (F × S)).comp (inr ℂ F S))
  have hL₂ : 2 ≤ L := hR.trans hL
  have hL₀ : 0 ≤ L := by linarith
  have hR₀ : 0 ≤ R := by linarith
  have hT' : ‖T‖ ≤ L := hT.trans hL
  have c₁₂ : ‖C₁₂‖ ≤ L := by
    apply opNorm_le_bound _ hL₀
    intro b
    change ‖(T (0, b, 0)).1‖ ≤ _
    refine (_root_.norm_fst_le _).trans ((T.le_of_opNorm_le hT' _).trans ?_)
    simp
  have c₁₃ : ‖C₁₃‖ ≤ L := by
    apply opNorm_le_bound _ hL₀
    intro b
    change ‖(T (0, 0, b)).1‖ ≤ _
    refine (_root_.norm_fst_le _).trans ((T.le_of_opNorm_le hT' _).trans ?_)
    simp
  have c₂₃ : ‖C₂₃‖ ≤ L := by
    apply opNorm_le_bound _ hL₀
    intro b
    change ‖(T (0, 0, b)).2.1‖ ≤ _
    refine (_root_.norm_fst_le _).trans ((_root_.norm_snd_le _).trans
      ((T.le_of_opNorm_le hT' _).trans ?_))
    simp
  have slow (H : F →L[ℂ] S) : ∃ Z, sylvester A B Z = H ∧ ‖Z‖ ≤ L * ‖H‖ := by
    obtain ⟨Z, he, hn⟩ := sylvester_solve A B zero_le_one hD hd
      (fun t _ => norm_exp_of_skew A (slowPhase_skew hl hp) t) hB H
    refine ⟨Z, he, hn.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hLD) (norm_nonneg _))⟩
    gcongr
    linarith
  have fastSolve (H : F →L[ℂ] F) : ∃ Z, sylvester B' B Z = H ∧ ‖Z‖ ≤ L * ‖H‖ := by
    obtain ⟨Z, he, hn⟩ := sylvester_solve B' B hR₀ hD hd hYb hB H
    exact ⟨Z, he, hn.trans (mul_le_mul_of_nonneg_right hLD (norm_nonneg _))⟩
  exact bounded_inverse (sylvester T B) (pow_nonneg hL₀ _)
    (triangular_sylvester A B' A C₁₂ C₁₃ C₂₃ T B hL₂ c₁₂ c₁₃ c₂₃
      (quotient_diagonal hf ht hp hpf hJ P hX hY) slow fastSolve slow)

end BoundaryLayers.FastColumns
