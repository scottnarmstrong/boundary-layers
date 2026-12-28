/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeSum.NeumannInputs
public import BoundaryLayers.Statements.Regularity.Outputs
import all BoundaryLayers.Proofs.Regularity.ConeSum.Common
import BoundaryLayers.Proofs.Regularity.ConeSum.Geometry
import BoundaryLayers.Proofs.Regularity.Series.CapGeometry

/-! The normal-dependent limiting output. -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace BoundaryLayers.ConeSum

/-- The zeroth-order expansion bounds the output difference on a rational cap. -/
private theorem sphereEstimate {D : ℕ} (h4 : RegKernelExpansion.Stmt) (hD : 1 ≤ D)
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)} (he : IsFrame e)
    {C : ℕ → ℕ → ℕ → ℝ} {K₀ B T} (hT : SphereSeries (F := F) C e K₀ B T)
    {k : PhaseMode (D + 1)} (hk : PrimitiveVector k) :
    ∃ C', ∀ θ r, ‖θ‖ = 1 → 0 < r → r ≤ 1 / 2 →
      ‖T (capPoint (direction k) (e k) (r • θ)) - T (direction k)‖ ≤ C' * r := by
  have hrep {x y : PhaseSeq (D + 1) F} (h : PhaseRep 1 0 x y) : y = x :=
    lp.ext (funext fun j => by simpa [phaseWeight] using h j)
  obtain ⟨K₀', hK, hs, hb⟩ := hT.smooth 0
  have hKeq : K₀' = K₀ := funext fun x => hrep (hK x)
  rw [hKeq] at hs hb
  have hB (j : PhaseMode (D + 1)) (hj : PrimitiveVector j) (N : ℕ) :
      ConeProfile (fun l => C 0 l N * (‖lattice j‖ ^ N)⁻¹) (B j) := by
    obtain ⟨B', hrepB, hprofile⟩ := hT.profile 0 j hj
    have hEq : B' = B j := funext fun z => hrep (hrepB z)
    rw [hEq] at hprofile
    exact hprofile N
  have hshell : IsOpen (shell (D + 1)) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hpolar : IsOpen (polarDomain (Point D)) :=
    isOpen_Ioi.prod
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  have hKern : KernelSeries (C 0) e (fun z => K₀ z.1) (fun j z => B j z.1) (fun n _ => T n) := by
    refine ⟨hs.comp contDiffOn_fst (fun _ hz => hz.1), ?_, fun _ _ _ => rfl,
      ?_, ?_, fun _ _ _ _ => rfl, ?_, fun n hn _ => hT.hasSum n hn⟩
    · exact fun j z hz => (norm_iteratedFDeriv_fst_le j hshell hz.1 hs).trans (hb j z.1 hz.1)
    · exact fun j hj => (hB j hj 0).1.comp contDiffOn_fst (fun _ hz => hz.1)
    · exact fun j hj l N z hz => (norm_iteratedFDeriv_fst_le l hpolar hz.1 (hB j hj N).1).trans
        ((hB j hj N).2.1 l z.1 hz.1)
    · exact fun j hj z hz hr _ => hT.support j hj z hz hr
  obtain ⟨C', hExp⟩ := h4 D (C 0) hD
  obtain ⟨β, _, _, hβ₀, hβ⟩ := (hExp (PhaseSeq (D + 1) F) e _ _ _ he hKern).1 k hk
  exact ⟨C' 0, fun θ r hθ hr hr' => by simpa [hβ₀] using hβ 0 r θ 0 hr hr' hθ⟩

/-- Assemble the outputs of the fixed arrays into a linear map of the normal coefficients. -/
public theorem combineNeumannOutputs {D m : ℕ} (h4 : RegKernelExpansion.Stmt) (hD : 1 ≤ D)
    {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)} (he : IsFrame e)
    {k : PhaseMode (D + 1)} (hk : PrimitiveVector k)
    {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
    (x : TangentIndex (D + 1) → PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
    (h : ∀ a, ∃ C K₀ B T, SphereSeries C e K₀ B T ∧
      ∀ n, ‖n‖ = 1 → Tendsto (fun R : ℕ => ballGradient L R n (x a)) atTop (𝓝 (T n))) :
    ∃ (U : Point (D + 1) → Point (D + 1) →L[ℝ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))
      (C : ℝ), 0 ≤ C ∧
      (∀ n, ‖n‖ = 1 → ∀ w, Tendsto (fun R : ℕ => ballGradient L R n (∑ a, tangentCoeff a w • x a))
        atTop (𝓝 (U n w))) ∧
      ∀ θ r, ‖θ‖ = 1 → 0 < r → r ≤ 1 / 2 →
        ‖U (capPoint (direction k) (e k) (r • θ)) - U (direction k)‖ ≤ C * r := by
  classical
  choose Bnd K B T hT hlim using h
  choose c hc using fun a => sphereEstimate h4 hD he (hT a) hk
  let U n := ∑ a, (tangentCoeff a).smulRight (T a n)
  refine ⟨U, ∑ a, ‖tangentCoeff a‖ * max (c a) 0, by positivity, ?_, ?_⟩
  · intro n hn w
    have hl := tendsto_finsetSum Finset.univ fun a _ =>
      (tendsto_const_nhds (x := tangentCoeff a w)).smul (hlim a n hn)
    simpa [U, map_sum, ContinuousLinearMap.map_smul_of_tower] using hl
  · intro θ r hθ hr hr'
    let n := capPoint (direction k) (e k) (r • θ)
    have hDiff : U n - U (direction k) =
        ∑ a, (tangentCoeff a).smulRight (T a n - T a (direction k)) := by
      simp only [U, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      apply ContinuousLinearMap.ext
      intro w
      simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_sub]
    change ‖U n - U (direction k)‖ ≤ _
    rw [hDiff, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hc a θ r hθ hr hr').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)) (norm_nonneg _)

end BoundaryLayers.ConeSum
