/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Points
import BoundaryLayers.Proofs.Kink.NoDifferentiableRepresentative.Sphere
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue

/-! The sphere flow of a single tangential vector field. -/

open Set MeasureTheory NormedSpace ContinuousLinearMap

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d : ℕ}

@[expose] public def tangentGenerator (i j : Fin d) : Point d →L[ℝ] Point d :=
  (innerSL ℝ (basis i)).smulRight (basis j) - (innerSL ℝ (basis j)).smulRight (basis i)

@[simp] public theorem tangentGenerator_apply (i j : Fin d) (x : Point d) :
    tangentGenerator i j x = tangent x i j := by
  have hb (l : Fin d) : inner ℝ (basis l) x = x l := by
    rw [real_inner_comm]
    simp [basis, EuclideanSpace.inner_single_right]
  simp [tangentGenerator, tangent, hb]

private theorem tangentGenerator_star (i j : Fin d) :
    star (tangentGenerator i j) = -tangentGenerator i j := by
  rw [star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left]
  change inner ℝ x (tangentGenerator i j y) = inner ℝ (-(tangentGenerator i j x)) y
  have hb (l : Fin d) (z : Point d) : inner ℝ (basis l) z = z l := by
    rw [real_inner_comm]
    simp [basis, EuclideanSpace.inner_single_right]
  have hb' (l : Fin d) (z : Point d) : inner ℝ z (basis l) = z l :=
    (real_inner_comm (basis l) z).trans (hb l z)
  simp only [tangentGenerator_apply, tangent, inner_neg_left, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hb, hb']
  ring

public theorem tangent_unitary (i j : Fin d) (t : ℝ) :
    exp (t • tangentGenerator i j) ∈ unitary (Point d →L[ℝ] Point d) := by
  let : NormedAlgebra ℚ (Point d →L[ℝ] Point d) := NormedAlgebra.restrictScalars ℚ ℝ _
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, tangentGenerator_star, star_trivial, smul_neg]

/-- The rotations that preserve the boundary and its surface measure. -/
@[expose] public def sphereFlow (i j : Fin d) (t : ℝ) : Point d ≃ₗᵢ[ℝ] Point d :=
  Unitary.linearIsometryEquiv ⟨exp (t • tangentGenerator i j), tangent_unitary i j t⟩

public theorem sphereFlow_apply (i j : Fin d) (t : ℝ) (x : Point d) :
    sphereFlow i j t x = (exp (t • tangentGenerator i j)) x := rfl

@[simp] public theorem sphereFlow_zero (i j : Fin d) (x : Point d) :
    sphereFlow i j 0 x = x := by
  rw [sphereFlow_apply, zero_smul ℝ (tangentGenerator i j), exp_zero]
  rfl

public theorem sphereFlow_add (i j : Fin d) (s t : ℝ) (x : Point d) :
    sphereFlow i j (s + t) x = sphereFlow i j s (sphereFlow i j t x) := by
  let : NormedAlgebra ℚ (Point d →L[ℝ] Point d) := NormedAlgebra.restrictScalars ℚ ℝ _
  simp only [sphereFlow_apply]
  rw [add_smul s t (tangentGenerator i j)]
  let B := tangentGenerator i j
  have hc : Commute (s • B) (t • B) := by
    apply ContinuousLinearMap.ext
    intro y
    change s • B (t • B y) = t • B (s • B y)
    rw [map_smul, map_smul, smul_comm s t]
  rw [exp_add_of_commute hc]
  rfl

public theorem sphereFlow_hasDerivAt (i j : Fin d) (t : ℝ) (x : Point d) :
    HasDerivAt (fun s => sphereFlow i j s x) (tangent (sphereFlow i j t x) i j) t := by
  have h := (apply ℝ (Point d) x).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (tangentGenerator i j) t)
  change HasDerivAt (fun s => (exp (s • tangentGenerator i j)) x)
    (tangentGenerator i j ((exp (t • tangentGenerator i j)) x)) t at h
  simpa only [sphereFlow_apply, tangentGenerator_apply] using h

public theorem sphereFlow_lipschitz (i j : Fin d) (x : Point d) :
    LipschitzWith ⟨‖tangentGenerator i j‖ * ‖x‖, by positivity⟩
      (fun s => sphereFlow i j s x) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_eq_norm]
  apply convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun r _ => (sphereFlow_hasDerivAt i j r x).differentiableAt)
  · intro r _
    rw [(sphereFlow_hasDerivAt i j r x).deriv, ← tangentGenerator_apply]
    exact ((tangentGenerator i j).le_opNorm _).trans_eq
      (congrArg (‖tangentGenerator i j‖ * ·) ((sphereFlow i j r).norm_map x))
  · trivial
  · trivial

public theorem sphereFlow_boundary {Ω : Domain d} (hd : 2 ≤ d)
    (hball : Ω.interior = Metric.ball 0 1) (i j : Fin d) (t : ℝ) {x : Point d} :
    sphereFlow i j t x ∈ boundary Ω ↔ x ∈ boundary Ω := by
  obtain ⟨hb, _⟩ := KinkBallNormal.proof Ω hd hball
  simp [hb]

public theorem sphereFlow_surface {Ω : Domain d} (hd : 2 ≤ d)
    (hball : Ω.interior = Metric.ball 0 1) (i j : Fin d) (t : ℝ) :
    MeasurePreserving (sphereFlow i j t) (surface Ω) (surface Ω) := by
  let e := sphereFlow i j t
  refine ⟨e.continuous.measurable, ?_⟩
  change Measure.map e (surface Ω) = surface Ω
  have hs : e ⁻¹' boundary Ω = boundary Ω := Set.ext (fun _ => sphereFlow_boundary hd hball i j t)
  have hm : MeasurableEmbedding (⇑e) := e.toHomeomorph.measurableEmbedding
  simp only [surface]
  conv_lhs => rw [← hs, ← hm.restrict_map, e.isometry.map_euclideanHausdorffMeasure]
  rw [e.surjective.range_eq, Measure.restrict_univ]

end BoundaryLayers.DenseKinks
