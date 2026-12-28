/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Ball.Arrays

/-! The orthogonal split at a pole. -/

namespace BoundaryLayers.Ball

open ContinuousLinearMap

noncomputable section

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S T : Finset (PhaseMode d)}

@[expose] public def includeArray (S T : Finset (PhaseMode d)) :
    ModeArray S H →L[ℂ] ModeArray T H :=
  (arrayRestrict T H).comp (arrayExtend S H)

@[expose] public def oneMode (T : Finset (PhaseMode d)) (k : PhaseMode d) :
    H →L[ℂ] ModeArray T H :=
  (arrayRestrict T H).comp (lp.singleContinuousLinearMap ℂ (fun _ : PhaseMode d => H) 2 k)

public theorem include_apply (u : ModeArray S H) (k : T) :
    includeArray S T u k = if hk : k.val ∈ S then u ⟨k, hk⟩ else 0 := by
  rw [includeArray, comp_apply, restrict_apply, extend_apply]

public theorem include_adjoint_apply (u : ModeArray T H) (k : S) :
    ContinuousLinearMap.adjoint (includeArray S T : ModeArray S H →L[ℂ] ModeArray T H) u k =
      if hk : k.val ∈ T then u ⟨k, hk⟩ else 0 := by
  rw [includeArray, adjoint_comp]
  change ((arrayRestrict S H).comp (ContinuousLinearMap.adjoint (arrayRestrict T H))) u k = _
  have h : ContinuousLinearMap.adjoint (arrayRestrict T H) = arrayExtend T H := adjoint_adjoint _
  rw [h, comp_apply, restrict_apply, extend_apply]

public theorem oneMode_apply (k : PhaseMode d) (v : H) (i : T) :
    oneMode T k v i = if i.val = k then v else 0 := by
  rw [oneMode, comp_apply, restrict_apply, lp.singleContinuousLinearMap_apply]
  split_ifs with h
  · rw [h, lp.single_apply_self]
  · exact lp.single_apply_ne _ _ _ h

public theorem oneMode_adjoint_apply (k : PhaseMode d) (u : ModeArray T H) :
    ContinuousLinearMap.adjoint (oneMode T k : H →L[ℂ] ModeArray T H) u = arrayExtend T H u k := by
  apply ext_inner_left ℂ
  intro v
  rw [oneMode, adjoint_inner_right, comp_apply, arrayRestrict, adjoint_inner_left,
    lp.singleContinuousLinearMap_apply, lp.inner_single_left]

public theorem include_norm (hST : S ⊆ T) (u : ModeArray S H) :
    ‖includeArray S T u‖ = ‖u‖ := restrict_extend_norm hST u

public theorem oneMode_norm {k : PhaseMode d} (hk : k ∈ T) (v : H) :
    ‖oneMode T k v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single (⟨k, hk⟩ : T)]
  · simp [oneMode_apply]
  · intro i _ hi
    have h : i.val ≠ k := fun eq => hi (Subtype.ext eq)
    simp [oneMode_apply, h]
  · simp

public theorem poleSplit_arrays {A B T : Finset (PhaseMode d)} (hA : A ⊆ T) (hB : B ⊆ T)
    (hAB : Disjoint A B) (hT : ∀ k ∈ T, k ∈ A ∨ k ∈ B) :
    PoleSplit (fun k : A => (oneMode T k : H →L[ℂ] ModeArray T H))
      (includeArray B T : ModeArray B H →L[ℂ] ModeArray T H) := by
  refine ⟨fun k => oneMode_norm (hA k.2), include_norm hB, ?_, ?_, ?_⟩
  · intro j k v w hjk
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [oneMode_apply, oneMode_apply]
    by_cases hi : i.val = j.val
    · have hik : i.val ≠ k.val := fun h => hjk (Subtype.ext (hi.symm.trans h))
      simp [hik]
    · simp [hi]
  · intro j v f
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [oneMode_apply, include_apply]
    by_cases hi : i.val = j.val
    · have hn : i.val ∉ B := fun h => (Finset.disjoint_left.mp hAB) (hi ▸ j.2) h
      simp [hn]
    · simp [hi]
  · intro u
    apply PiLp.ext
    intro i
    change PiLp.proj (𝕜 := ℂ) 2 (fun _ : T => H) i
        (∑ k : A, oneMode T k (ContinuousLinearMap.adjoint (oneMode T k) u)) +
      includeArray B T (ContinuousLinearMap.adjoint (includeArray B T) u) i = u i
    rw [map_sum, include_apply]
    simp only [PiLp.proj_apply, oneMode_apply, oneMode_adjoint_apply]
    rcases hT i i.2 with hi | hi
    · rw [Finset.sum_eq_single (⟨i, hi⟩ : A)]
      · rw [ite_eq_left rfl, extend_apply, dite_eq_left i.2,
          dite_eq_right (Finset.disjoint_left.mp hAB hi), add_zero]
      · intro j _ hj
        exact ite_eq_right (fun h => hj (Subtype.ext h.symm))
      · simp
    · rw [Finset.sum_eq_zero, zero_add, dite_eq_left hi, include_adjoint_apply, dite_eq_left i.2]
      intro j _
      exact ite_eq_right (fun h => (Finset.disjoint_left.mp hAB) (h ▸ j.2) hi)

end

end BoundaryLayers.Ball
