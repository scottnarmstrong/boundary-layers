/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.FastColumns.PoleQuotient

/-! Block coordinates for the graph at the center of a continuation ball. -/

noncomputable section

open ContinuousLinearMap

namespace BoundaryLayers.FastColumns

variable {F U W G : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

@[expose] public def complement (fast : F →L[ℂ] U) (D : F →L[ℂ] F) :
    (slowKernel fast × F × slowKernel fast) →L[ℂ] U × U :=
  let S := slowKernel fast
  let tail := snd ℂ S (F × S)
  ((slowKernel fast).subtypeL.comp (fst ℂ S (F × S))).prod
    ((fast.comp (D.comp ((fst ℂ F S).comp tail))) + S.subtypeL.comp ((snd ℂ F S).comp tail))

@[expose] public def quotient (fast : F →L[ℂ] U) (hf : ∀ f, ‖fast f‖ = ‖f‖)
    (X J : F →L[ℂ] F) (P : F →L[ℂ] slowKernel fast) :
    U × U →L[ℂ] (slowKernel fast × F × slowKernel fast) :=
  let p := (adjoint fast).comp (fst ℂ U U)
  let s := slowProjection fast hf
  (s.comp (fst ℂ U U) - P.comp p).prod
    ((J.comp ((adjoint fast).comp (snd ℂ U U) - X.comp p)).prod (s.comp (snd ℂ U U)))

public theorem quotient_diagonal {fast : F →L[ℂ] U} {o : LayerOps U W G}
    (hf : ∀ f, ‖fast f‖ = ‖f‖)
    (ht : ∀ u, adjoint fast u = 0 → o.tangent u = 0)
    (hp : ∀ u, adjoint fast u = 0 → adjoint fast (o.phase u) = 0)
    (hpf : ∀ f, fast (adjoint fast (o.phase (fast f))) = o.phase (fast f))
    {X Y J : F →L[ℂ] F} (hJ : ∀ f, J ((Y - X) f) = f)
    (P : F →L[ℂ] slowKernel fast) (hX : GraphInvariant (compress fast o).generator X)
    (hY : GraphInvariant (compress fast o).generator Y) :
    let S := slowKernel fast
    let A := slowPhase fast o.phase hp
    let B := graphGenerator (compress fast o).generator Y
    let T := (quotient fast hf X J P).comp (o.generator.comp (complement fast (Y - X)))
    let C₁₂ := ((fst ℂ S (F × S)).comp T).comp ((inr ℂ S (F × S)).comp (inl ℂ F S))
    let C₁₃ := ((fst ℂ S (F × S)).comp T).comp ((inr ℂ S (F × S)).comp (inr ℂ F S))
    let C₂₃ := ((fst ℂ F S).comp ((snd ℂ S (F × S)).comp T)).comp
      ((inr ℂ S (F × S)).comp (inr ℂ F S))
    ∀ y, T y = (A y.1 + C₁₂ y.2.1 + C₁₃ y.2.2, B y.2.1 + C₂₃ y.2.2, A y.2.2) := by
  dsimp only
  intro y
  let S := slowKernel fast
  let T := (quotient fast hf X J P).comp (o.generator.comp (complement fast (Y - X)))
  have h₁ (s : S) : T (s, 0, 0) = (slowPhase fast o.phase hp s, 0, 0) := by
    change quotient fast hf X J P (o.generator (s, fast ((Y - X) 0) + (0 : S))) = _
    simp only [map_zero, Submodule.coe_zero, add_zero]
    rw [generator_slow_potential (ht s s.property)]
    have hps := hp s s.property
    have hv : slowProjection fast hf (o.phase s) = slowPhase fast o.phase hp s := by
      apply Subtype.ext
      change o.phase s - fast (adjoint fast (o.phase s)) = o.phase s
      rw [hps, map_zero, sub_zero]
    change (slowProjection fast hf (o.phase s) - P (adjoint fast (o.phase s)),
      J (adjoint fast 0 - X (adjoint fast (o.phase s))), slowProjection fast hf 0) = _
    simp [hv, hps]
  have h₂ (b : F) : (T (0, b, 0)).2 =
      (graphGenerator (compress fast o).generator Y b, 0) := by
    change (J (adjoint fast (o.generator ((0 : S), fast ((Y - X) b) + (0 : S))).2 -
      X (adjoint fast (o.generator ((0 : S), fast ((Y - X) b) + (0 : S))).1)),
      slowProjection fast hf (o.generator ((0 : S), fast ((Y - X) b) + (0 : S))).2) = _
    simp only [Submodule.coe_zero, add_zero]
    have e := backward_residual_intertwines (fast := fast) (o := o) hX hY b
    change adjoint fast (o.generator (0, fast ((Y - X) b))).2 -
      X (adjoint fast (o.generator (0, fast ((Y - X) b))).1) = _ at e
    rw [e, hJ, slow_flux_projection hf ht hp hpf]
    have hf' (f : F) : slowProjection fast hf (fast f) = 0 := by
      apply Subtype.ext
      change fast f - fast (adjoint fast (fast f)) = 0
      rw [fast_adjoint_apply hf, sub_self]
    rw [hf', map_zero]
  have h₃ (s : S) : (T (0, 0, s)).2.2 = slowPhase fast o.phase hp s := by
    change slowProjection fast hf (o.generator ((0 : S), fast ((Y - X) 0) + s)).2 = _
    simp only [map_zero, Submodule.coe_zero, zero_add]
    rw [slow_flux_projection hf ht hp hpf]
    congr 1
    apply Subtype.ext
    change (s : U) - fast (adjoint fast s) = s
    rw [show adjoint fast (s : U) = 0 from s.property, map_zero, sub_zero]
  have hy : T y = T (y.1, 0, 0) + T (0, y.2.1, 0) + T (0, 0, y.2.2) := by
    rw [← map_add, ← map_add]
    rcases y with ⟨s, b, h⟩
    simp
  change T y =
    (slowPhase fast o.phase hp y.1 + (T (0, y.2.1, 0)).1 + (T (0, 0, y.2.2)).1,
      graphGenerator (compress fast o).generator Y y.2.1 + (T (0, 0, y.2.2)).2.1,
      slowPhase fast o.phase hp y.2.2)
  rw [hy, h₁]
  apply Prod.ext
  · rfl
  · change (0 + (T (0, y.2.1, 0)).2 + (T (0, 0, y.2.2)).2) = _
    rw [zero_add, h₂, Prod.mk_add_mk, zero_add, h₃]

@[expose] public def forwardLift (fast : F →L[ℂ] U)
    (X : F →L[ℂ] F) (P : F →L[ℂ] slowKernel fast) : F →L[ℂ] U × U :=
  (fast + (slowKernel fast).subtypeL.comp P).prod (fast.comp X)

public theorem centered_decomposition {fast : F →L[ℂ] U} (hf : ∀ f, ‖fast f‖ = ‖f‖)
    (X D J : F →L[ℂ] F) (hDJ : ∀ f, D (J f) = f)
    (P : F →L[ℂ] slowKernel fast) (z : U × U) :
    forwardLift fast X P (adjoint fast z.1) +
        complement fast D (quotient fast hf X J P z) = z := by
  apply Prod.ext
  · change fast (adjoint fast z.1) + (P (adjoint fast z.1) : U) +
      ((z.1 - fast (adjoint fast z.1)) - (P (adjoint fast z.1) : U)) = _
    abel
  · change fast (X (adjoint fast z.1)) +
      (fast (D (J (adjoint fast z.2 - X (adjoint fast z.1)))) + (z.2 - fast (adjoint fast z.2))) = _
    rw [hDJ, map_sub]
    abel

public theorem fast_projection_lift {fast : F →L[ℂ] U} (hf : ∀ f, ‖fast f‖ = ‖f‖)
    (X : F →L[ℂ] F) (P : F →L[ℂ] slowKernel fast) (f : F) :
    adjoint fast (forwardLift fast X P f).1 = f := by
  change adjoint fast (fast f + P f) = f
  rw [map_add, fast_adjoint_apply hf, show adjoint fast (P f : U) = 0 from (P f).property, add_zero]

public theorem quotient_lift {fast : F →L[ℂ] U} (hf : ∀ f, ‖fast f‖ = ‖f‖)
    (X J : F →L[ℂ] F) (P : F →L[ℂ] slowKernel fast) (f : F) :
    quotient fast hf X J P (forwardLift fast X P f) = 0 := by
  have hf' := fast_projection_lift hf X P f
  apply Prod.ext
  · apply Subtype.ext
    change (fast f + (P f : U)) - fast (adjoint fast (fast f + P f)) - (P (adjoint fast
      (fast f + P f)) : U) = 0
    change adjoint fast (fast f + P f) = f at hf'
    rw [hf']
    abel
  · change (J (adjoint fast (fast (X f)) - X (adjoint fast (forwardLift fast X P f).1)),
      slowProjection fast hf (fast (X f))) = (0, 0)
    rw [hf', fast_adjoint_apply hf, sub_self, map_zero]
    congr 1
    apply Subtype.ext
    change fast (X f) - fast (adjoint fast (fast (X f))) = 0
    rw [fast_adjoint_apply hf, sub_self]

public theorem fast_projection_complement {fast : F →L[ℂ] U} (D : F →L[ℂ] F)
    (y : slowKernel fast × F × slowKernel fast) :
    adjoint fast (complement fast D y).1 = 0 :=
  y.1.property

public theorem quotient_complement {fast : F →L[ℂ] U} (hf : ∀ f, ‖fast f‖ = ‖f‖)
    (X D J : F →L[ℂ] F) (hJD : ∀ f, J (D f) = f)
    (P : F →L[ℂ] slowKernel fast) (y : slowKernel fast × F × slowKernel fast) :
    quotient fast hf X J P (complement fast D y) = y := by
  have hzero := fast_projection_complement D y
  have hh : adjoint fast (fast (D y.2.1) + (y.2.2 : U)) = D y.2.1 := by
    rw [map_add, fast_adjoint_apply hf,
      show adjoint fast (y.2.2 : U) = 0 from y.2.2.property, add_zero]
  apply Prod.ext
  · change slowProjection fast hf y.1 - P (adjoint fast (complement fast D y).1) = _
    rw [hzero, map_zero, sub_zero]
    apply Subtype.ext
    change (y.1 : U) - fast (adjoint fast y.1) = _
    rw [show adjoint fast (y.1 : U) = 0 from y.1.property, map_zero, sub_zero]
  · change (J (adjoint fast (fast (D y.2.1) + y.2.2) -
      X (adjoint fast (complement fast D y).1)),
      slowProjection fast hf (fast (D y.2.1) + y.2.2)) = _
    rw [hzero, map_zero, sub_zero, hh, hJD]
    refine Prod.ext ?_ ?_
    · rfl
    · apply Subtype.ext
      change fast (D y.2.1) + (y.2.2 : U) - fast (adjoint fast (fast (D y.2.1) + y.2.2)) = _
      rw [hh]
      abel

public theorem frame_norms {fast : F →L[ℂ] U} (hf : ∀ f, ‖fast f‖ = ‖f‖)
    (X Y J : F →L[ℂ] F) (P : F →L[ℂ] slowKernel fast) {R : ℝ}
    (hR : 2 ≤ R) (hX : ‖X‖ ≤ R) (hY : ‖Y‖ ≤ R) (hJ : ‖J‖ ≤ R) (hP : ‖P‖ ≤ R) :
    ‖forwardLift fast X P‖ ≤ R ^ 2 ∧ ‖complement fast (Y - X)‖ ≤ R ^ 3 ∧
      ‖quotient fast hf X J P‖ ≤ R ^ 3 := by
  have hR₀ : 0 ≤ R := by linarith
  have hR₁ : 1 ≤ R := by linarith
  have hR₂ : 1 + R ≤ R ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) hR₀]
  have hR₃ : 2 * R + 1 ≤ R ^ 3 := by
    have hp := mul_le_mul_of_nonneg_right hR (sq_nonneg R)
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) hR₀]
  have h2 : 2 + R ≤ R ^ 3 := by linarith
  have hR' : R * (1 + R) ≤ R ^ 3 := by
    simpa only [← pow_succ'] using mul_le_mul_of_nonneg_left hR₂ hR₀
  have hfast : ‖fast‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun f => by rw [hf, one_mul]
  have hn : ‖adjoint fast‖ ≤ 1 := by simpa using hfast
  refine ⟨opNorm_le_bound _ (by positivity) ?_, opNorm_le_bound _ (by positivity) ?_,
    opNorm_le_bound _ (by positivity) ?_⟩
  · intro f
    change max ‖fast f + (P f : U)‖ ‖fast (X f)‖ ≤ _
    rw [hf, max_le_iff]
    refine ⟨(norm_add_le _ _).trans ?_, (X.le_of_opNorm_le hX _).trans ?_⟩
    · rw [hf]
      calc
        _ ≤ ‖f‖ + R * ‖f‖ := add_le_add_right (P.le_of_opNorm_le hP _) _
        _ = (1 + R) * ‖f‖ := by ring
        _ ≤ _ := by gcongr
    · exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f)
  · intro y
    change max ‖(y.1 : U)‖ ‖fast ((Y - X) y.2.1) + (y.2.2 : U)‖ ≤ _
    rw [max_le_iff]
    have h₁ := _root_.norm_fst_le y
    have h₂ := (_root_.norm_fst_le y.2).trans (_root_.norm_snd_le y)
    have h₃ := (_root_.norm_snd_le y.2).trans (_root_.norm_snd_le y)
    have hD : ‖Y - X‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
    refine ⟨h₁.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith)), (norm_add_le _ _).trans ?_⟩
    rw [hf]
    calc
      _ ≤ (2 * R) * ‖y‖ + ‖y‖ := add_le_add
        (((Y - X).le_of_opNorm_le hD _).trans (by gcongr)) h₃
      _ = (2 * R + 1) * ‖y‖ := by ring
      _ ≤ _ := by gcongr
  · intro z
    change max ‖slowProjection fast hf z.1 - P (adjoint fast z.1)‖
      (max ‖J (adjoint fast z.2 - X (adjoint fast z.1))‖ ‖slowProjection fast hf z.2‖) ≤ _
    have h₁ : ‖adjoint fast z.1‖ ≤ ‖z‖ :=
      (by simpa using (adjoint fast).le_of_opNorm_le hn z.1 : ‖adjoint fast z.1‖ ≤ ‖z.1‖).trans
        (_root_.norm_fst_le z)
    have h₂ : ‖adjoint fast z.2‖ ≤ ‖z‖ :=
      (by simpa using (adjoint fast).le_of_opNorm_le hn z.2 : ‖adjoint fast z.2‖ ≤ ‖z.2‖).trans
        (_root_.norm_snd_le z)
    simp only [max_le_iff]
    refine ⟨(norm_sub_le _ _).trans ?_, (J.le_of_opNorm_le hJ _).trans ?_,
      ((slowProjection fast hf).le_of_opNorm_le (slowProjection_norm fast hf) _).trans ?_⟩
    · calc
        _ ≤ 2 * ‖z‖ + R * ‖z‖ := add_le_add
          (((slowProjection fast hf).le_of_opNorm_le (slowProjection_norm fast hf) _).trans
            (by gcongr; exact _root_.norm_fst_le z))
          ((P.le_of_opNorm_le hP _).trans (by gcongr))
        _ = (2 + R) * ‖z‖ := by ring
        _ ≤ _ := by gcongr
    · calc
        _ ≤ R * (‖z‖ + R * ‖z‖) := by
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hR₀
          exact add_le_add h₂ ((X.le_of_opNorm_le hX _).trans (by gcongr))
        _ = (R * (1 + R)) * ‖z‖ := by ring
        _ ≤ _ := by gcongr
    · gcongr
      · linarith
      · exact _root_.norm_snd_le z

end BoundaryLayers.FastColumns
