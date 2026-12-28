/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Ball.Layer
public import BoundaryLayers.Proofs.Regularity.Ball.Split
public import BoundaryLayers.Proofs.Regularity.Ball.Modes

/-! Entries of the fast and slow layers. -/

open ContinuousLinearMap

namespace BoundaryLayers.Ball

variable {d m : ℕ} (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
  (R : ℕ) (n : Point d)

public theorem tangent_apply {S : Finset (PhaseMode d)} (u : ModeArray S (PhaseVec (Fin m)))
    (k : modeBall d R) :
    (ballOps L R S n).tangent u k =
      if hk : k.val ∈ S then Complex.I • normalMap (project n (phaseFreq k)) (u ⟨k, hk⟩) else 0 := by
  change arrayRestrict _ _
    (arrayExtend S _ (arrayDiag S (fun k => Complex.I • normalMap (project n (phaseFreq k))) u)) k = _
  rw [restrict_apply, extend_apply]
  split_ifs with hk
  · rw [diag_apply, smul_apply]
  · rfl

public theorem phase_apply {S : Finset (PhaseMode d)} (u : ModeArray S (PhaseVec (Fin m))) (k : S) :
    (ballOps L R S n).phase u k = (Complex.I * (phaseA n k : ℂ)) • u k := by
  change arrayDiag S (fun k => (Complex.I * (phaseA n k : ℂ)) • ContinuousLinearMap.id ℂ _) u k = _
  rw [diag_apply, smul_apply, ContinuousLinearMap.id_apply]

public theorem tangent_include {S T : Finset (PhaseMode d)} (hST : S ⊆ T) :
    (ballOps L R T n).tangent.comp (includeArray S T) = (ballOps L R S n).tangent := by
  ext u k
  rw [comp_apply, tangent_apply, tangent_apply]
  by_cases hk : k.val ∈ S
  · rw [dite_eq_left hk, dite_eq_left (hST hk), include_apply, dite_eq_left hk]
  · rw [dite_eq_right hk]
    split_ifs with ht
    · rw [include_apply, dite_eq_right hk, map_zero, smul_zero]
    · rfl

public theorem embed_include {S T : Finset (PhaseMode d)} (hST : S ⊆ T) :
    (ballOps L R T n).embed.comp (includeArray S T) = (ballOps L R S n).embed := by
  apply ContinuousLinearMap.ext
  intro u
  change arrayRestrict _ _ (arrayExtend T _ (arrayRestrict T _ (arrayExtend S _ u))) =
    arrayRestrict _ _ (arrayExtend S _ u)
  rw [extend_restrict_extend hST]

public theorem ball_fastPart {S T : Finset (PhaseMode d)} (hST : S ⊆ T) :
    (ballOps L R T n).fastPart (includeArray S T) = ballOps L R S n := by
  have ht := tangent_include L R n hST
  have he := embed_include L R n hST
  have hp : (ContinuousLinearMap.adjoint (includeArray S T)).comp
      ((ballOps L R T n).phase.comp (includeArray S T)) = (ballOps L R S n).phase := by
    ext u k
    rw [comp_apply, include_adjoint_apply, dite_eq_left (hST k.2), comp_apply,
      phase_apply, phase_apply, include_apply, dite_eq_left k.2]
  unfold LayerOps.fastPart
  rw [ht, he, hp]
  rfl

public theorem phase_oneMode {S : Finset (PhaseMode d)} (k : PhaseMode d) (v : PhaseVec (Fin m)) :
    (ballOps L R S n).phase (oneMode S k v) = (Complex.I * (phaseA n k : ℂ)) • oneMode S k v := by
  apply PiLp.ext
  intro j
  rw [phase_apply, PiLp.smul_apply, oneMode_apply]
  split_ifs with h
  · rw [h]
  · simp

public theorem tangent_oneMode {S : Finset (PhaseMode d)} {k : PhaseMode d} (hk : k ∈ S)
    (v : PhaseVec (Fin m)) :
    (ballOps L R S n).tangent (oneMode S k v) =
      oneMode (modeBall d R) k (Complex.I • normalMap (project n (phaseFreq k)) v) := by
  ext j
  rw [tangent_apply, oneMode_apply]
  by_cases h : j.val = k
  · rw [dite_eq_left (h ▸ hk), oneMode_apply, ite_eq_left h, ite_eq_left h, h]
  · rw [ite_eq_right h]
    split_ifs
    · rw [oneMode_apply, ite_eq_right h, map_zero, smul_zero]
    · rfl

public theorem phase_fast_orthogonal {S T : Finset (PhaseMode d)} {j : PhaseMode d}
    (hj : j ∉ S) (v : PhaseVec (Fin m)) (u : ModeArray S (PhaseVec (Fin m))) :
    inner ℂ (oneMode T j v) ((ballOps L R T n).phase (includeArray S T u)) = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [oneMode_apply, phase_apply, include_apply]
  by_cases h : i.val = j
  · rw [dite_eq_right (fun hi => hj (h ▸ hi)), smul_zero, inner_zero_right]
  · rw [ite_eq_right h, inner_zero_left]

public theorem tangent_fast_orthogonal {S T : Finset (PhaseMode d)} {j : PhaseMode d}
    (hj : j ∉ S) (v : PhaseGrad d m) (u : ModeArray S (PhaseVec (Fin m))) :
    inner ℂ (oneMode (modeBall d R) j v) ((ballOps L R T n).tangent (includeArray S T u)) = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [oneMode_apply, tangent_apply]
  by_cases h : i.val = j
  · split_ifs with hi
    · rw [include_apply, dite_eq_right (fun hi => hj (h ▸ hi)), map_zero, smul_zero, inner_zero_right]
    · rw [inner_zero_right]
  · rw [ite_eq_right h, inner_zero_left]

public theorem oneMode_orthogonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : Finset (PhaseMode d)} {j k : PhaseMode d} (hjk : j ≠ k) (v w : H) :
    inner ℂ (oneMode S j v) (oneMode S k w) = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [oneMode_apply, oneMode_apply]
  by_cases h : i.val = j
  · rw [ite_eq_right (fun hk => hjk (h.symm.trans hk)), inner_zero_right]
  · rw [ite_eq_right h, inner_zero_left]

end BoundaryLayers.Ball
