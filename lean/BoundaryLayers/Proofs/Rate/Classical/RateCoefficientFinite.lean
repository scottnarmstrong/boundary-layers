/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.Problems
public import BoundaryLayers.Defs.Found.Problems

/-! Finite bounds for coefficient entries and their derivatives. SZ17 L163–175 and L279–299. -/

open Set
open scoped ContDiff

namespace BoundaryLayers

public theorem rateCompactCell (d : ℕ) :
    IsCompact {x : Point d | ∀ i, x i ∈ Icc (0 : ℝ) 1} := by
  let coordinates := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  have hbox : {x : Point d | ∀ i, x i ∈ Icc (0 : ℝ) 1} =
      coordinates ⁻¹' (univ.pi fun _ => Icc (0 : ℝ) 1) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi]
    rfl
  rw [hbox]
  exact coordinates.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)

public theorem rateFiniteCompactBound {I X : Type*} [Finite I] [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (f : I → X → ℝ)
    (hf : ∀ i, ContinuousOn (f i) K) :
    ∃ B > 0, ∀ i x, x ∈ K → f i x ≤ B := by
  classical
  choose b hb using fun i => hK.bddAbove_image (hf i)
  obtain ⟨B, hB⟩ := (finite_range b).bddAbove
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro i x hx
  exact (hb i (mem_image_of_mem _ hx)).trans ((hB ⟨i, rfl⟩).trans (le_max_left _ _))

/-- The order-zero bound for the bounded-domain solver uses the full entries. -/
public theorem rateScaledCoeffZero {d m : ℕ} (Ω : Domain d) {A : Coeff d m}
    (hA : SmoothCoeffNear (closure Ω.interior) A) :
    ∃ M ≥ 0, ScaledCoeffBound 0 1 Ω.interior M A := by
  have hK : IsCompact (closure Ω.interior) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure Ω.bounded.closure
  let f (a : Fin d × Fin d × Fin m × Fin m) (x : Point d) :=
    ‖A x a.1 a.2.1 a.2.2.1 a.2.2.2‖
  obtain ⟨M, hM, hb⟩ := rateFiniteCompactBound hK f (fun a => by
    obtain ⟨U, _, hU, hs⟩ := hA a.1 a.2.1 a.2.2.1 a.2.2.2
    exact (hs.continuousOn.mono hU).norm)
  refine ⟨M, hM.le, ?_⟩
  intro i j α β r hr x hx
  have : r = 0 := Nat.eq_zero_of_le_zero hr
  subst r
  simpa [f] using hb (i, j, α, β) x (subset_closure hx)

/-- Smooth entries are bounded at every finite order on the fundamental cell. -/
public theorem RateCoefficientFinite.proof : RateCoefficientFinite.Stmt := by
  intro d m A k hA
  let f (a : Fin (k + 1) × Fin d × Fin d × Fin m × Fin m) (x : Point d) :=
    ‖iteratedFDeriv ℝ (a.1 : ℕ) (fun y => A y a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) x‖
  obtain ⟨M, hM, hb⟩ := rateFiniteCompactBound (rateCompactCell d) f (fun a =>
    ((hA.2 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2).continuous_iteratedFDeriv
      (by simp)).norm.continuousOn)
  refine ⟨M, hM, ?_⟩
  intro r hr x hx i j α β
  exact hb (⟨r, Nat.lt_succ_of_le hr⟩, i, j, α, β) x (fun l => Ico_subset_Icc_self (hx l))

end BoundaryLayers
