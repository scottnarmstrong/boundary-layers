/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.ConeTerms
import BoundaryLayers.Proofs.Regularity.RationalLayer.Decay
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The continuous linear form attached to the Green integral. -/

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace BoundaryLayers.ConeGreen

variable {d m : ℕ}

@[expose] public noncomputable def greenComponent (A : Coeff d m) (ν : Point d)
    (v v' : LiftFunction d m) (i : Fin d) (θ : Point d) (t : ℝ) : ℝ :=
  inner ℝ (fderiv ℝ v' (θ, t) (ν, 1)) (liftFlux A ν v i (θ, t)) +
    inner ℝ (liftFlux (adjoint A) ν v' i (θ, t)) (fderiv ℝ v (θ, t) (ν, 1))

/-- The Green integral is linear in the normal displacement as soon as its coordinate integrals exist. -/
public theorem exists_layerGreen_clm (A : Coeff d m) (ν : Point d) (v v' : LiftFunction d m)
    (hθ : ∀ t > 0, ∀ i, Integrable (fun θ => greenComponent A ν v v' i θ t) (torus d))
    (ht : ∀ i, IntegrableOn (fun t => average fun θ => greenComponent A ν v v' i θ t) (Ioi 0)) :
    ∃ L : Point d →L[ℝ] ℝ, ∀ ω, L ω = layerGreen A ν ω v v' := by
  let a (i : Fin d) := -∫ t in Ioi (0 : ℝ), average fun θ => greenComponent A ν v v' i θ t
  let L : Point d →ₗ[ℝ] ℝ :=
    { toFun := fun ω => ∑ i, ω i * a i
      map_add' := fun ω₁ ω₂ => by
        simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r ω => by
        simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, RingHom.id_apply] }
  refine ⟨L.toContinuousLinearMap, fun ω => ?_⟩
  change (∑ i, ω i * a i) = _
  unfold layerGreen
  have h (t : ℝ) (ht' : 0 < t) :
      (average fun θ =>
        inner ℝ (fderiv ℝ v' (θ, t) (ν, 1)) (∑ i, ω i • liftFlux A ν v i (θ, t)) +
        inner ℝ (∑ i, ω i • liftFlux (adjoint A) ν v' i (θ, t)) (fderiv ℝ v (θ, t) (ν, 1))) =
      ∑ i, ω i * average (fun θ => greenComponent A ν v v' i θ t) := by
    unfold average
    simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right, ← Finset.sum_add_distrib,
      ← mul_add, greenComponent]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · exact fun i _ => (hθ t ht' i).const_mul _
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht' => h t ht')]
  rw [integral_finsetSum _ (fun i _ => (ht i).const_mul (ω i)), ← Finset.sum_neg_distrib]
  simp only [a, integral_const_mul, mul_neg]

/-- The Green integral depends only on the layers on the closed cylinder. -/
public theorem layerGreen_congr {A : Coeff d m} {ν ω : Point d} {u u' v v' : LiftFunction d m}
    (h : EqOn u v (cylinder d)) (h' : EqOn u' v' (cylinder d)) :
    layerGreen A ν ω u u' = layerGreen A ν ω v v' := by
  unfold layerGreen
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  change 0 < t at ht
  congr 1
  funext θ
  have he (f g : LiftFunction d m) (hfg : EqOn f g (cylinder d)) :
      f =ᶠ[𝓝 (θ, t)] g := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds ht] with z hz
    exact hfg (le_of_lt hz)
  have hd := (he u v h).fderiv_eq (𝕜 := ℝ)
  have hd' := (he u' v' h').fderiv_eq (𝕜 := ℝ)
  simp only [liftFlux, liftDeriv, hd, hd']

end BoundaryLayers.ConeGreen
